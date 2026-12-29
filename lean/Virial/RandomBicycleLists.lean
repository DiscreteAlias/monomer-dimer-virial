import Virial.RandomBicyclePatterns
import Virial.RandomBicycleRelative

/-! From arbitrary finite labelled sets to the signed lists used by
the second moment estimate. Empty sets are included. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle

variable {ι : Type*} {N M z D x y : ℝ}

private def enumerateSet (S : Finset ι) (f : ι → ℝ) (i : ℕ) : ℝ :=
  if h : i < Fintype.card ↥S then f ((Fintype.equivFin ↥S).symm ⟨i,h⟩) else 0

private theorem enumerate_total (S : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ range (Fintype.card ↥S), enumerateSet S f i = ∑ a ∈ S, f a := by
  let e := Fintype.equivFin ↥S
  symm
  refine sum_bij (fun i hi => (e ⟨i,hi⟩).val) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_range.mpr (e ⟨i,hi⟩).isLt
  · intro i hi j hj h
    exact congrArg Subtype.val (e.injective (Fin.ext h))
  · intro i hi
    let j := e.symm ⟨i,mem_range.mp hi⟩
    exact ⟨j.val,j.property,congrArg Fin.val (e.apply_symm_apply ⟨i,mem_range.mp hi⟩)⟩
  · intro i hi
    change f i = enumerateSet S f (e ⟨i,hi⟩).val
    rw [enumerateSet,dif_pos (e ⟨i,hi⟩).isLt]
    change f i = f (e.symm (e ⟨i,hi⟩)).val
    rw [e.symm_apply_apply]

def Patterns.ofSet (S : Finset ι) (f g : ι → ℝ) (hd : 1 ≤ D)
    (hf : x = ∑ i ∈ S, f i) (hg : y = ∑ i ∈ S, g i)
    (he : ∀ i ∈ S, |f i - g i| ≤ D/N * |g i|)
    (hm : D * (∑ i ∈ S, |g i|) ≤ M*z) : Patterns N M z x y where
  size := Fintype.card ↥S
  actual := enumerateSet S f
  leading := enumerateSet S g
  D := D
  large := hd
  sum_actual := hf.trans (enumerate_total S f).symm
  sum_leading := hg.trans (enumerate_total S g).symm
  local_error i hi := by
    simp only [enumerateSet,dif_pos (mem_range.mp hi)]
    exact he _ (Subtype.property _)
  mass := by
    have ha : ∀ i, |enumerateSet S g i| = enumerateSet S (fun a => |g a|) i := by
      intro i
      unfold enumerateSet
      split <;> simp
    simp_rw [ha,enumerate_total]
    exact hm

theorem Near.signed {a b δ : ℝ} (h : Near δ a b) (w : ℝ) :
    |a*w-b*w| ≤ δ*|b*w| := by
  rw [← sub_mul,abs_mul,abs_mul,abs_of_nonneg h.nonneg,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.error (abs_nonneg _)

def Patterns.weighted (S : Finset ι) (f g w : ι → ℝ) (hd : 1 ≤ D)
    (hf : x = ∑ i ∈ S, f i*w i) (hg : y = ∑ i ∈ S, g i*w i)
    (he : ∀ i ∈ S, Near (D/N) (f i) (g i))
    {C : ℝ} (hw : ∀ i ∈ S, |w i| ≤ C)
    (hm : D * ((∑ i ∈ S, g i)*C) ≤ M*z) : Patterns N M z x y :=
  Patterns.ofSet S _ _ hd hf hg (fun i hi => (he i hi).signed (w i)) (by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith : 0 ≤ D)) hm
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [abs_mul,abs_of_nonneg (he i hi).nonneg]
    exact mul_le_mul_of_nonneg_left (hw i hi) (he i hi).nonneg)

end Virial.RandomMatching.Bicycle
