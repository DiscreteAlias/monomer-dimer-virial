import Virial.RandomBicycleTilt

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Explore

variable {n k N m : ℕ}

theorem old_fee (hn : 0 < N) (k : ℕ) :
    (N:ℝ)⁻¹ * (reward k N * bend k ^ 2) = 1 / ((k:ℝ)+1)^2 := by
  have hb := bend_pos k
  have h : 0 < (N:ℝ) := by positivity
  unfold reward
  field_simp

theorem fee_limit (hm : m < k) :
    ((2*k:ℕ) * (1/((k:ℝ)+1)^2) + (8+512*(bend k)⁻¹)) * pace k m ≤ pace k (m+1) := by
  have h1 : (m:ℝ) ≤ k := by exact_mod_cast hm.le
  have h2 : (0:ℝ) ≤ k := by positivity
  have h3 : ((k:ℝ)+1+m) ≤ 2*((k:ℝ)+1) := by linarith
  have h4 : ((2*k:ℕ) * (1/((k:ℝ)+1)^2) + (8+512*(bend k)⁻¹)) ≤ 8 + 3/((k:ℝ)+1) := by
    unfold bend
    push_cast
    field_simp
    <;> nlinarith
  refine (mul_le_mul_of_nonneg_right h4 (pace_pos k m).le).trans ?_
  have h5 : 3/((k:ℝ)+1)*((k:ℝ)+1+m) ≤ 6 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  unfold pace
  rw [pow_succ]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h5 (show 0 ≤ (8:ℝ)^m by positivity),
    show 0 ≤ (8:ℝ)^m by positivity]

def options (j : Fin 9) : Finset (Finset (Fin 9)) :=
  ((univ.erase j).powerset).filter fun S => 1 ≤ S.card

theorem turn_fee (k : ℕ) (j : Fin 9) :
    (∑ S ∈ options j, (if S.card = 1 then (1:ℝ) else (bend k)⁻¹)) ≤ 8 + 512*(bend k)⁻¹ := by
  let P := (options j).filter fun S => S.card = 1
  have hc : P.card ≤ 8 := by
    have hsub : P ⊆ (univ.erase j).image (fun a => ({a} : Finset (Fin 9))) := by
      intro S hS
      obtain ⟨hs,he⟩ := mem_filter.mp hS
      have hk := mem_powerset.mp (mem_filter.mp hs).1
      obtain ⟨a,rfl⟩ := card_eq_one.mp he
      exact mem_image.mpr ⟨a,hk (mem_singleton_self _),rfl⟩
    exact (card_le_card hsub).trans (card_image_le.trans (by simp))
  have hu : (options j).card ≤ 512 := by
    exact card_le_univ _ |>.trans (by simp)
  have hb := bend_pos k
  calc
    _ ≤ ∑ S ∈ options j, ((if S.card = 1 then (1:ℝ) else 0) + (bend k)⁻¹) := by
      refine sum_le_sum fun S _ => ?_
      split <;> simp [hb.le]
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
      exact add_le_add (by exact_mod_cast hc) (mul_le_mul_of_nonneg_right (by exact_mod_cast hu)
        (by positivity))

end Virial.RandomMatching.Bicycle.Explore
