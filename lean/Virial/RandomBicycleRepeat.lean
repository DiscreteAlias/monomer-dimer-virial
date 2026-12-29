import Virial.RandomBicycleProduct

/-!
# Cycle repetitions in a completion of a common subgraph

At most three distinct simple cycles are available. Each repeat uses
a fixed edge or a whole free segment. The two sums of geometric rates
for two completions will be taken separately.
-/
noncomputable section
open Finset
namespace Virial.RandomMatching.Bicycle

variable {r B : ℝ}

/-- The length of a cycle, as a function of two variable path lengths.
For a missing cycle use a dummy code and suppress its positive indices. -/
structure Route where
  fixed : ℕ
  first : ℕ
  second : ℕ
  pays : 1 ≤ fixed + first + second

structure Routes where
  x : Route
  y : Route
  z : Route

def Routes.uses (a : Routes) (f : Route → ℕ) (i j k : ℕ) :=
  i * f a.x + j * f a.y + k * f a.z

theorem Routes.charge (a : Routes) (i j k : ℕ) :
    i+j+k ≤ a.uses Route.fixed i j k + a.uses Route.first i j k +
      a.uses Route.second i j k := by
  have h (v : Route) (m : ℕ) : m ≤ m*v.fixed + m*v.first + m*v.second := by
    simpa only [mul_one, mul_add] using Nat.mul_le_mul_left m v.pays
  unfold uses
  have hx := h a.x i
  have hy := h a.y j
  have hz := h a.z k
  omega

/-- For each of the two positions one can use a path, or the unit
series if no cycle traverses that position and the path is absent. -/
structure Completion (r B : ℝ) where
  routes : Routes
  left : ℕ → Segment r B
  right : ℕ → Segment r B
  left_count : ∀ i j k, (left (routes.uses Route.first i j k)).repeats =
    routes.uses Route.first i j k
  right_count : ∀ i j k, (right (routes.uses Route.second i j k)).repeats =
    routes.uses Route.second i j k
  includeThird : Bool

def Completion.two (hr : 6 ≤ r) {K L : ℕ → ℝ}
    (hk : PathBound r B K) (hl : PathBound r B L) (a : Routes) (b : Bool) :
    Completion r B :=
  ⟨a,Segment.path hr hk,Segment.path hr hl,fun _ _ _ => rfl,fun _ _ _ => rfl,b⟩

def Completion.one (hr : 6 ≤ r) (hb : 1 ≤ B) {K : ℕ → ℝ}
    (hk : PathBound r B K) (a : Routes)
    (ha : a.x.second = 0 ∧ a.y.second = 0 ∧ a.z.second = 0) (b : Bool) :
    Completion r B :=
  ⟨a,Segment.path hr hk,fun _ => Segment.empty (by linarith) hb,fun _ _ _ => rfl,
    by intro i j k; simp [Segment.empty,Routes.uses,ha.1,ha.2.1,ha.2.2],b⟩

def Completion.piece (F : Completion r B) (t h i j k : ℕ) : ℝ :=
  (-1:ℝ)^(i+j+k) * contribution t h (F.routes.uses Route.fixed i j k)
    (F.left (F.routes.uses Route.first i j k)) (F.right (F.routes.uses Route.second i j k))

def Completion.total (F : Completion r B) (t h : ℕ) : ℝ :=
  ∑ i ∈ range (t+1), ∑ j ∈ range (t+1),
    ∑ k ∈ range (if F.includeThird then t+1 else 1), F.piece t h i j k

def cap (B r : ℝ) (t : ℕ) := 65^3 * B^2 * (t+1:ℝ) * r^t

theorem piece_bound (hr : 6 ≤ r) (hb : 1 ≤ B)
    (F : Completion r B) (t h i j k : ℕ) :
    |F.piece t h i j k| * r^h ≤ cap B r t * (1/2:ℝ)^(i+j+k) := by
  rw [Completion.piece,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  apply contribution_bound hr hb
  rw [F.left_count,F.right_count]
  exact F.routes.charge i j k

private theorem half (n : ℕ) : ∑ i ∈ range n, (1/2:ℝ)^i ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
  rw [show (1/2 : ℝ) - 1 = -(1/2) by norm_num, div_neg, div_div_eq_mul_div, div_one]
  linarith [show 0 < (1/2:ℝ)^n by positivity]

theorem repeat_sum {m : ℕ} {x : ℕ → ℝ} {A w : ℝ}
    (ha : 0 ≤ A) (hw : 0 ≤ w)
    (hx : ∀ i ∈ range m, |x i| * w ≤ A * (1/2:ℝ)^i) :
    |∑ i ∈ range m, x i| * w ≤ A * 2 := by
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hw).trans ?_
  rw [sum_mul]
  exact (sum_le_sum hx).trans (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (half _) ha)

theorem completion_bound (hr : 6 ≤ r) (hb : 1 ≤ B)
    (F : Completion r B) (t h : ℕ) :
    |F.total t h| * r^h ≤ cap B r t * 8 := by
  have hr0 : 0 ≤ r := by linarith
  have hw := pow_nonneg hr0 h
  have hc : 0 ≤ cap B r t := by unfold cap; positivity
  unfold Completion.total
  rw [show cap B r t * 8 = cap B r t * 2 * 2 * 2 by ring]
  refine repeat_sum (by positivity) hw fun i _ => ?_
  rw [show cap B r t * 2 * 2 * (1/2:ℝ)^i =
    cap B r t * (1/2:ℝ)^i * 2 * 2 by ring]
  refine repeat_sum (by positivity) hw fun j _ => ?_
  rw [show cap B r t * (1/2:ℝ)^i * 2 * (1/2:ℝ)^j =
    cap B r t * (1/2:ℝ)^(i+j) * 2 by rw [pow_add]; ring]
  refine repeat_sum (by positivity) hw fun k _ => ?_
  rw [mul_assoc,← pow_add]
  exact piece_bound hr hb F t h i j k

end Virial.RandomMatching.Bicycle
