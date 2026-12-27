import Virial.RandomCovariance

/-! Exact covariance of individual coordinates under a common permutation. -/
noncomputable section
open Finset
namespace Virial.RandomMatching

variable {n q j : ℕ}

theorem coord_sum {β : Type*} [Fintype β] (hq : 2 ≤ q) (hj : j ≤ n)
    (F : β → ℕ → ℝ) :
    coord n q (fun i => ∑ p, F p i) j = ∑ p, coord n q (F p) j := by
  refine coord_unique hq _ (fun k => ∑ p, coord n q (F p) k) ?_ j hj
  intro i hi
  simp only [sum_mul]
  rw [sum_comm (s := range (n+1))]
  exact sum_congr rfl fun p _ => level_expansion hi hq (F p)

theorem coord_times (hq : 2 ≤ q) (hj : j ≤ n) (F : ℕ → ℝ) (a : ℝ) :
    coord n q (fun i => F i * a) j = coord n q F j * a := by
  refine coord_unique hq _ (fun k => coord n q F k * a) ?_ j hj
  intro i hi
  rw [level_expansion hi hq F, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

variable {α : Type*} [Fintype α] [DecidableEq α] {S T B C : Finset α}

theorem covar_collapse (hq : 2 ≤ q) (hj : j ≤ n) (hN : Fintype.card α = (q+1)*n)
    (hS : S.card = n) (hT : T.card = n) (hB : B.card = n) (hC : C.card = n) :
    covar S T B C (zonal n q j) (zonal n q j) =
      covar S T B C (fun t => kernel ((q+1)*n) n t n) (zonal n q j) := by
  let b (i : ℕ) := covar S T B C (fun t => kernel ((q+1)*n) n t i) (zonal n q j)
  refine Eq.trans ?_ (recover_level hq hj b (fun i hi =>
    covar_level_step hi hS hT hB hC hN (walk_zonal hq hj)))
  unfold b covar
  rw [coord_sum hq hj (fun p i => kernel ((q+1)*n) n (hit S B p) i * zonal n q j (hit T C p))]
  exact sum_congr rfl fun p _ => (coord_times hq hj _ _).symm

theorem covar_diag (hq : 2 ≤ q) (hj : j ≤ n) (hN : Fintype.card α = (q+1)*n)
    (hS : S.card = n) (hB : B.card = n) (hC : C.card = n) :
    covar S S B C (zonal n q j) (zonal n q j) =
      (Fintype.card (Equiv.Perm α):ℝ) * zonal n q j (B ∩ C).card := by
  rw [covar_collapse hq hj hN hS hS hB hC, ← kernel_total hq le_rfl hS hB hN, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : hit S B p < n
  · simp [kernel, Nat.choose_eq_zero_of_lt h]
  · have h₁ : S ∩ B.image p.symm = S := eq_of_subset_of_card_le inter_subset_left
      (by rw [hS]; exact le_of_not_gt h)
    have h₂ : S = B.image p.symm := eq_of_subset_of_card_le
      (by rw [← h₁]; exact inter_subset_right)
      (by rw [card_image_of_injective _ p.symm.injective, hB, hS])
    have e : hit S C p = (B ∩ C).card := by
      rw [hit, h₂, ← image_inter _ _ p.symm.injective, card_image_of_injective _ p.symm.injective]
    rw [e]

/-- Addition formula for the endpoint-normalized levels. -/
theorem zonal_addition (hq : 2 ≤ q) (hj : j ≤ n) (hN : Fintype.card α = (q+1)*n)
    (hS : S.card = n) (hT : T.card = n) (hB : B.card = n) (hC : C.card = n) :
    zonal n q j n * covar S T B C (zonal n q j) (zonal n q j) =
      (Fintype.card (Equiv.Perm α):ℝ) * zonal n q j (B ∩ C).card * zonal n q j (S ∩ T).card := by
  obtain ⟨h,hh⟩ := radial_exists n B C (zonal n q j) (zonal n q j)
  have hsize : 2*n ≤ Fintype.card α := by
    rw [hN]
    exact Nat.mul_le_mul_right n (by omega)
  have hw : ∀ t, t ≤ n → walk ((q+1)*n) n h t = -rate ((q+1)*n) j * h t := by
    intro t ht
    obtain ⟨U,hU,hu⟩ := realize_inter hsize hS ht
    have hv := covar_exchanges _ _ hS hU hB hh
    rw [hN, hu] at hv
    have hsu := hh S U hS hU
    rw [hu] at hsu
    rw [← hv, ← hsu]
    unfold covar
    simp_rw [walk_zonal hq hj, mul_assoc]
    rw [mul_sum]
  have hs := hh S S hS hS
  rw [inter_self, hS, covar_diag hq hj hN hS hB hC] at hs
  rw [hh S T hS hT, hs]
  exact walk_proportional (by rw [hN] at hsize; exact hsize) hw
    (fun t _ => walk_zonal hq hj t) ((card_le_card inter_subset_left).trans hS.le)

end Virial.RandomMatching
