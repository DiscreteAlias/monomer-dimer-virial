import Virial.RandomBicycleRelative
import Mathlib.Data.Fintype.CardEmbedding

/-! Count simultaneous extensions of a named common part.
The two completions share one injection constraint, even on equal
base vertices. The squeeze uses no independence of the accepted sites. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle

variable {N k b j : ℕ}

def choices (old : Finset (Fin b × Fin N)) (base : Fin j → Fin b) :=
  univ.filter fun z : Fin j → Fin N =>
    Function.Injective (fun i => (base i,z i)) ∧ ∀ i, (base i,z i) ∉ old

theorem choices_card (old : Finset (Fin b × Fin N)) (base : Fin j → Fin b)
    (hk : old.card + j ≤ k) :
    (N-k)^j ≤ (choices old base).card ∧ (choices old base).card ≤ N^j := by
  let T : Finset (Fin N) := univ \ old.image Prod.snd
  have ht : N - old.card ≤ T.card := by
    rw [show T = univ \ old.image Prod.snd by rfl,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin]
    exact Nat.sub_le_sub_left card_image_le _
  have hi : Fintype.card (Fin j ↪ ↥T) ≤ (choices old base).card := by
    rw [← card_univ]
    apply card_le_card_of_injOn (fun e : Fin j ↪ ↥T => fun i => (e i).val)
    · intro e _
      refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
      · intro i l he
        exact e.injective (Subtype.ext (congrArg Prod.snd he))
      · intro i he
        exact (mem_sdiff.mp (e i).property).2 (mem_image_of_mem Prod.snd he)
    · intro e _ f _ he
      exact Function.Embedding.ext fun i => Subtype.ext (congrFun he i)
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe] at hi
  refine ⟨(Nat.pow_le_pow_left (show N-k ≤ T.card+1-j by omega) j).trans
    ((Nat.pow_sub_le_descFactorial T.card j).trans hi),?_⟩
  simpa only [Fintype.card_fun,Fintype.card_fin] using card_le_univ (choices old base)

theorem choices_estimate (old : Finset (Fin b × Fin N)) (base : Fin j → Fin b)
    (hk : old.card + j ≤ k) (hn : k < N) :
    Near (loss k N) ((choices old base).card:ℝ) ((N:ℝ)^j) := by
  obtain ⟨hl,hu⟩ := choices_card old base hk
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hr : (k:ℝ)/N ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast hn.le)
  have he : (j:ℝ)*((k:ℝ)/N) ≤ loss k N := by
    rw [loss,← mul_div_assoc,sq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show j ≤ k by omega)) (by positivity)) hN.le
  have hb := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -((k:ℝ)/N)) j
  have hd : (1-loss k N)*(N:ℝ)^j ≤ (choices old base).card := by
    calc
      _ ≤ (1 + -((k:ℝ)/N))^j * (N:ℝ)^j :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((N:ℝ)-k)^j := by
        rw [← mul_pow, add_mul,one_mul,neg_mul,div_mul_cancel₀ _ hN.ne',sub_eq_add_neg]
      _ ≤ _ := by rw [← Nat.cast_sub hn.le]; exact_mod_cast hl
  have hx : ((choices old base).card:ℝ) ≤ (N:ℝ)^j := by exact_mod_cast hu
  refine ⟨by positivity,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hx)]
  linarith

theorem fresh_mass (old : Finset (Fin b × Fin N)) (base : Fin j → Fin b)
    (hk : old.card + j ≤ k) (hn : k < N) {r : ℕ} {w : ℝ} (hw : 0 ≤ w) :
    Near (loss k N) (∑ _z ∈ choices old base, w / (N:ℝ)^(j+r)) (w / (N:ℝ)^r) := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h := (choices_estimate old base hk hn).scale
    (show 0 ≤ w / (N:ℝ)^(j+r) by positivity)
  rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [show w / (N:ℝ)^(j+r) * (N:ℝ)^j = w / (N:ℝ)^r by rw [pow_add]; field_simp] at h
  exact h

end Virial.RandomMatching.Bicycle
