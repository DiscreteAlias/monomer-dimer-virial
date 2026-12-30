import Virial.RandomConnectedMargins

/-!
# One-route mixing through the turn averages indexed by side and class
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

variable {n d : ℕ} {B : Mask n d} {t M ε E : ℝ}

abbrev Sector (d : ℕ) := Bool × Fin d

def sector (B : Mask n d) (x : Port n) : Sector d := (x.1,shade B x)

def row (B : Mask n d) (s : Sector d) :=
  univ.filter fun z : Port n => z.1 ≠ s.1 ∧ shade B z = s.2

/-- The action on functions of only the current side and label.
Rows never reached by a slot are irrelevant. -/
def average (B : Mask n d) (g : Sector d → ℝ) (s : Sector d) :=
  ∑ z : Port n, (if z ∈ row B s then ((row B s).card : ℝ)⁻¹ else 0) *
    ((g (sector B (turn z false)) + g (sector B (turn z true)))/2)

theorem turn_row (B : Mask n d) (g : Sector d → ℝ) (x : Port n) :
    expectation (kernel turn (draw B) x)
      (fun y => (g (sector B y.1) + g (sector B y.2))/2) = average B g (sector B x) := by
  have hh : pool B x = row B (sector B x) := by ext z; simp [pool,row,sector]
  rw [push,expectation,average]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z ∈ row B (sector B x) <;> simp [draw,Noise.uniform,hh,hz]

theorem mean_close (P : Law X) (f g : X → ℝ) (h : ∀ x, |f x - g x| ≤ E) :
    |expectation P f - expectation P g| ≤ E := by
  conv_rhs => rw [← avg_const P E]
  simp only [expectation,← sum_sub_distrib,← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun x _ => ?_))
  rw [abs_mul,abs_of_nonneg (P.nonneg x)]
  exact mul_le_mul_of_nonneg_left (h x) (P.nonneg x)

variable {i : Fin d} {l : ℕ} {g : ℕ → Sector d → ℝ}

/-- Reference rows can be those of the ideal mask. Errors propagate
additively, with no factor exponential in the path length. -/
theorem walk_stable
    (h0 : ∀ x, |feature B i x - g 0 (sector B x)| ≤ E)
    (hs : ∀ j < l, ∀ x, |average B (g j) (sector B x) - g (j+1) (sector B x)| ≤ ε)
    (j : ℕ) (hj : j ≤ l) (x : Port n) :
    |Fork.walk (kernel turn (draw B)) (feature B i) j x - g j (sector B x)| ≤ E + j*ε := by
  induction j generalizing x with
  | zero => simpa [Fork.walk] using h0 x
  | succ j ih =>
    rw [Fork.walk,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    refine (abs_sub_le _ (average B (g j) (sector B x)) _).trans
      (add_le_add ?_ (hs j hj x))
    rw [← turn_row]
    refine mean_close _ _ _ (fun y => ?_)
    obtain ⟨h₁,h₂⟩ := abs_le.mp (ih (by omega) y.1)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (ih (by omega) y.2)
    exact abs_le.mpr ⟨by linarith only [h₁,h₃],by linarith only [h₂,h₄]⟩

theorem mixed_of_rows
    (h0 : ∀ x, |feature B i x - g 0 (sector B x)| ≤ E)
    (hs : ∀ j < l, ∀ x, |average B (g j) (sector B x) - g (j+1) (sector B x)| ≤ ε)
    (hc : ∀ j ≤ l, ∀ x, |g j (sector B x)| + (E+j*ε) ≤ M * t^j) :
    Fork.Mixed (kernel turn (draw B)) (feature B i) t M l := by
  intro j hj x
  have hw := walk_stable h0 hs j hj x
  have h := hc j hj x
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hw).1,neg_le_abs (g j (sector B x))],
    by linarith [(abs_le.mp hw).2,le_abs_self (g j (sector B x))]⟩


theorem mixed_at_depth {C R : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hR : 0 ≤ R)
    (h0 : ∀ x, |feature B i x - g 0 (sector B x)| ≤ E)
    (hs : ∀ j < l, ∀ x, |average B (g j) (sector B x) - g (j+1) (sector B x)| ≤ ε)
    (hc : ∀ j ≤ l, ∀ x, |g j (sector B x)| ≤ C*t^j)
    (he : E+l*ε ≤ R*t^l) :
    Fork.Mixed (kernel turn (draw B)) (feature B i) t (C+R) l := by
  refine mixed_of_rows h0 hs (fun j hj x => ?_)
  rw [add_mul]
  refine add_le_add (hc j hj x) (le_trans ?_ (he.trans ?_))
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hε)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht ht' hj) hR


end Route
end Virial.RandomMatching.Connected

