import Virial.RandomBicycleProductLaw

/-! The two independent slot prices have unit row and column sums,
and individual entries at most the reciprocal sheet count. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle
open Inverse.Estimation Inverse.Lift Inverse.Noise

variable {b N : ℕ} {P : Law (Pairing (sheets N) 9)}
  {u v : Inverse.Stub (sheets N) 9 → Fin b}

def slot (N : ℕ) (a b : ℕ) : ℝ := poolPrice N + if b = a then keep*(N:ℝ)⁻¹ else 0

theorem slot_bound (N a b : ℕ) : 0 ≤ slot N a b ∧ slot N a b ≤ (N:ℝ)⁻¹ := by
  have he : poolPrice N = (N:ℝ)⁻¹ / 10800 := by
    unfold poolPrice
    simp only [one_div,mul_inv_rev]
    ring
  have hz : 0 ≤ (N:ℝ)⁻¹ := by positivity
  rw [slot,he,keep]
  split <;> constructor <;> linarith

theorem slot_sum (a : Fin b) (w : Inverse.Stub (sheets N) 9 → Fin b)
    (hc : (univ.filter (fun x => w x = a)).card = N) (hn : 0 < N) :
    ∑ x, slot N a (w x) = 1 := by
  simp only [slot,Fin.val_inj,sum_add_distrib,← sum_filter,sum_const,hc,nsmul_eq_mul,
    card_univ,Inverse.Stub,Fintype.card_prod,Fintype.card_fin]
  unfold poolPrice keep sheets
  push_cast
  have hN : 0 < (N:ℝ) := by positivity
  field_simp
  <;> ring

theorem slot_rows (h : Uniform P u v N) (hn : 0 < N)
    (i : Inverse.Stub (sheets N) 9) :
    (∑ j, slot N (u i) (v j)) = 1 ∧ (∑ j, slot N (u j) (v i)) = 1 := by
  obtain ⟨p,hp⟩ := h.exists_perm
  constructor
  · apply slot_sum _ _ _ hn
    rw [← hp i]
    exact h.card _
  · have he (j : Inverse.Stub (sheets N) 9) : slot N (u j) (v i) = slot N (v i) (u j) := by
      simp [slot,eq_comm]
    simp_rw [he]
    apply slot_sum _ _ _ hn
    have hh := pop_balance hp (v i)
    unfold pop at hh
    rw [h.card] at hh
    exact_mod_cast hh

end Virial.RandomMatching.Bicycle
