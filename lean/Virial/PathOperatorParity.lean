import Virial.Green
import Virial.SpectralMeasureUnit

/-!
# Oddness of the Green function on a tree

The sign change on words of odd length fixes the root and anticommutes
with adjacency. We apply it directly to the resolvent equation.
-/

noncomputable section
open scoped InnerProductSpace

namespace Virial.Spectral

variable {V : Type*} [DecidableEq V]
variable {A : TreeSpace V →L[ℂ] TreeSpace V}

private def changeParity (f : TreeSpace V) : TreeSpace V :=
  ⟨fun l => (-1 : ℂ) ^ l.length * f l, by
    apply memℓp_gen
    simpa [norm_mul] using (lp.memℓp f).summable (by norm_num)⟩

private lemma changeParity_apply (f : TreeSpace V) (l : List V) :
    changeParity f l = (-1 : ℂ) ^ l.length * f l := rfl

private lemma map_changeParity (C : List V → Finset V)
    (ha : ∀ f l, A f l = parentTerm C f l + ∑ x ∈ C l, f (x :: l))
    (f : TreeSpace V) (l : List V) :
    A (changeParity f) l = -((-1 : ℂ) ^ l.length * A f l) := by
  have hp : parentTerm C (changeParity f) l =
      -((-1 : ℂ) ^ l.length * parentTerm C f l) := by
    cases l with
    | nil => simp [parentTerm]
    | cons x k =>
      by_cases hx : x ∈ C k <;>
        simp [parentTerm, hx, changeParity_apply, pow_succ]
  rw [ha, ha f, hp]
  simp only [changeParity_apply, List.length_cons, pow_succ]
  rw [← Finset.mul_sum]
  ring

private lemma root_resolvent_iff (hs : IsSelfAdjoint A) {z : ℂ} (hz : z.im ≠ 0)
    (w : TreeSpace V) :
    resolvent A z (root V) = w ↔ ∀ l, z * w l - A w l = root V l := by
  let B := algebraMap ℂ (TreeSpace V →L[ℂ] TreeSpace V) z - A
  have hB (v : TreeSpace V) (l : List V) : B v l = z * v l - A v l := by
    unfold B
    rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
    rfl
  have hleft : resolvent A z * B = 1 := Ring.inverse_mul_cancel _ (resolvent_unit hs hz)
  have hright : B * resolvent A z = 1 := Ring.mul_inverse_cancel _ (resolvent_unit hs hz)
  constructor
  · rintro rfl l
    rw [← hB, ← ContinuousLinearMap.mul_apply, hright, ContinuousLinearMap.one_apply]
  · intro h
    have hBw : B w = root V := by
      apply lp.ext
      funext l
      exact (hB w l).trans (h l)
    rw [← hBw, ← ContinuousLinearMap.mul_apply, hleft, ContinuousLinearMap.one_apply]

/-- Changing parity transfers the root resolvent equation from `z` to `-z`. -/
theorem path_green_neg (C : List V → Finset V) (hs : IsSelfAdjoint A)
    (ha : ∀ f l, A f l = parentTerm C f l + ∑ x ∈ C l, f (x :: l))
    (z : ℂ) (hz : z.im ≠ 0) :
    green A (root V) (-z) = -green A (root V) z := by
  let w := resolvent A z (root V)
  have hw := (root_resolvent_iff hs hz w).mp rfl
  have hn : (-z).im ≠ 0 := by simpa using hz
  have heq : resolvent A (-z) (root V) = -changeParity w := by
    refine (root_resolvent_iff hs hn _).mpr fun l => ?_
    simp only [map_neg, lp.coeFn_neg, Pi.neg_apply, map_changeParity C ha, changeParity_apply]
    calc
      _ = (-1 : ℂ) ^ l.length * (z * w l - A w l) := by ring
      _ = root V l := by
        rw [hw]
        cases l <;> simp [root, Pi.single_apply]
  unfold green
  rw [heq]
  change ⟪root V, -changeParity w⟫_ℂ = -⟪root V, w⟫_ℂ
  simp [root, lp.inner_single_left, lp.coeFn_neg, changeParity_apply]

end Virial.Spectral
