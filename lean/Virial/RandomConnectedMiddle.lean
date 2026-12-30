import Virial.RandomConnectedClamp

/-!
# The two ends of the second path

A closing edge already used by the first path requires both ends to
be in its set of ports. The missing factor of a class size on that
edge is charged only on the product of the terminal bounds.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

variable {T : X → Bool → X} {D : X → Law X} {A : Finset X} {M : X → X}
variable {ρ H : ℝ} {a b : Plan X} {x y : X}

theorem follow_le (T : X → Bool → X) (D : X → Law X) (x : X) (a : Plan X)
    {f : X → ℝ} (h : ∀ z, f z ≤ H) : follow T D x a f ≤ H := by
  induction a generalizing x with
  | nil => exact h x
  | cons e a ih =>
    obtain ⟨z,b⟩ := e
    rw [follow]
    linarith only [ih (T z b),read_le T D (T z (!b)) a.length h]

theorem read_add (T : X → Bool → X) (D : X → Law X) (x : X) (d : ℕ)
    (f g : X → ℝ) :
    read T D x d (fun z => f z + g z) = read T D x d f + read T D x d g := by
  simp only [read,mul_add,sum_add_distrib]

theorem read_mul (T : X → Bool → X) (D : X → Law X) (x : X) (d : ℕ)
    (f : X → ℝ) (c : ℝ) :
    read T D x d (fun z => f z * c) = read T D x d f * c := by
  simp only [read,sum_mul,mul_assoc]

def join (T : X → Bool → X) (D : X → Law X) (x y : X)
    (u v : ℕ) (g : X → X → ℝ) :=
  read T D x u fun i => read T D y v (g i)

def replay (T : X → Bool → X) (D : X → Law X) (x y : X)
    (a b : Plan X) (g : X → X → ℝ) :=
  follow T D x a fun i => follow T D y b (g i)

def toll (u v : ℕ) (ρ H : ℝ) :=
  ((u:ℝ)+v)*ρ*H + ((1/2:ℝ)^u + u*ρ) * ((1/2:ℝ)^v + v*ρ)

theorem two_arms (hρ : 0 ≤ ρ) (hr : Rare T D A ρ) (hH : 0 ≤ H)
    (ha : Aligned T A M x a) (hb : Aligned T A M y b)
    {g : X → X → ℝ} (hg : ∀ i j, 0 ≤ g i j) (hu : ∀ i j, g i j ≤ H) :
    join T (clamp D A M) x y a.length b.length g ≤
      replay T D x y a b g + ((a.length:ℝ)+b.length)*ρ*H := by
  let k := fun i => follow T D y b (g i)
  have h0 (i) : 0 ≤ k i := follow_nn _ _ _ _ (hg i)
  have h1 (i) : k i ≤ H := follow_le _ _ _ _ (hu i)
  have he := common_prefix hρ hr hH h0 h1 ha
  unfold join replay
  refine (read_mono T (clamp D A M) x a.length
    (fun i => common_prefix hρ hr hH (hg i) (hu i) hb)).trans ?_
  rw [read_add,read_const]
  unfold k at he
  linarith only [he]

theorem shared_cut (hρ : 0 ≤ ρ) (hr : Rare T D A ρ)
    (ha : Aligned T A M x a) (hb : Aligned T A M y b) :
    join T (clamp D A M) x y a.length b.length (fun i j => flag A i * flag A j) ≤
      ((1/2:ℝ)^a.length + a.length*ρ)*((1/2:ℝ)^b.length + b.length*ρ) := by
  let K := clamp D A M
  have hh (i : X) : read T K y b.length (fun j => flag A i * flag A j) =
      flag A i * read T K y b.length (flag A) := by
    simp only [read,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  unfold join
  change read T K x a.length (fun i => read T K y b.length (fun j => flag A i * flag A j)) ≤ _
  simp_rw [hh]
  rw [read_mul]
  exact mul_le_mul (terminal_bound hρ hr ha) (terminal_bound hρ hr hb)
    (read_nn _ _ _ _ (flag_nn A)) (by positivity)

/-- Includes even two identical paths. No factorization of compatible
path pairs is assumed. The enlarged sum ranges over all ordered scripts. -/
theorem middle_bound (hρ : 0 ≤ ρ) (hr : Rare T D A ρ) (hH : 0 ≤ H)
    (ha : Aligned T A M x a) (hb : Aligned T A M y b)
    {g c : X → X → ℝ} (hg : ∀ i j, 0 ≤ g i j) (hu : ∀ i j, g i j ≤ H)
    (hc : ∀ i j, c i j ≤ g i j + flag A i * flag A j) :
    join T (clamp D A M) x y a.length b.length c ≤
      replay T D x y a b g + toll a.length b.length ρ H := by
  let K := clamp D A M
  have hl : join T K x y a.length b.length c ≤
      join T K x y a.length b.length g +
      join T K x y a.length b.length (fun i j => flag A i * flag A j) := by
    unfold join
    rw [← read_add]
    refine read_mono _ _ _ _ fun i => ?_
    rw [← read_add]
    exact read_mono _ _ _ _ (hc i)
  rw [toll,← add_assoc]
  exact hl.trans (add_le_add (two_arms hρ hr hH ha hb hg hu) (shared_cut hρ hr ha hb))

end Route
end Virial.RandomMatching.Connected
