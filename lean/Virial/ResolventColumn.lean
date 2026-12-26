import Virial.Cavity
import Virial.PathOperatorParity
import Mathlib.Tactic.FieldSimp

/-!
# The resolvent column at positive activity
-/

noncomputable section
namespace Virial.Spectral
open Complex

def point (t : ℝ) : ℂ := I / (Real.sqrt t : ℂ)

theorem point_upper {t : ℝ} (ht : 0 < t) : 0 < (point t).im := by
  simp [point, div_ofReal_im, Real.sqrt_pos.2 ht]

theorem column_exists {V : Type*} [DecidableEq V] {C : List V → Finset V}
    {A : TreeSpace V →L[ℂ] TreeSpace V} (hs : IsSelfAdjoint A)
    (ha : ∀ f l, A f l = parentTerm C f l + ∑ x ∈ C l, f (x :: l))
    {t : ℝ} (ht : 0 < t) :
    ∃ (a : ℂ) (f : TreeSpace V), Column C t a f ∧
      f [] = point t * green A (root V) (point t) := by
  let a : ℂ := I * (Real.sqrt t : ℂ)
  let z := point t
  let u := resolvent A z (root V)
  let f : TreeSpace V := z • u
  have hu := (root_resolvent_iff hs (point_upper ht).ne' u).mp rfl
  have hsqrt : (Real.sqrt t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have haz : a * z = -1 := by
    unfold a z point
    rw [← mul_div_assoc, mul_right_comm, mul_div_cancel_right₀ _ hsqrt, I_mul_I]
  have eq (l : List V) : f l + a * A f l = root V l := by
    unfold f
    rw [map_smul]
    change z * u l + a * (z * A u l) = _
    rw [← mul_assoc, haz, neg_one_mul, ← sub_eq_add_neg]
    exact hu l
  refine ⟨a, f, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [a, mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt ht.le]
  · simp [a, norm_mul, Real.sq_sqrt ht.le]
  · simpa [ha, parentTerm, root, input] using eq []
  · intro l x hx
    have hh := eq (x :: l)
    rw [ha, parentTerm, if_pos hx, mul_add] at hh
    rw [show root V (x :: l) = 0 by simp [root, Pi.single_apply]] at hh
    unfold input
    linear_combination hh
  · change z * u [] = z * green A (root V) z
    congr 1
    simp [u, green, root, lp.inner_single_left]

end Virial.Spectral
