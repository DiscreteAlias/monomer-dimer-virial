import Virial.RandomBicycleFibreMass

/-! An explicit comparison before any asymptotic grouping.
All the terms on the right are deterministic sums of slot products. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle
open Inverse.Estimation Inverse.Lift Inverse.Bass

variable {n N t b : ℕ} {u v : Inverse.Stub n 9 → Fin b}
  {F : Base 9} {P : Law (Pairing n 9)}

theorem poly_nonneg (t : ℕ) : 0 ≤ polyWeight t := by unfold polyWeight; positivity
theorem tariff_pos (t : ℕ) : 0 < tariff t := lt_of_lt_of_le zero_lt_one (tariff_large _)
theorem total_nonneg (N : ℕ) (u v : Inverse.Stub n 9 → Fin b) (t : ℕ) :
    0 ≤ baseTotal N u v t := sum_nonneg fun _ _ => base_nonneg _ _ _ _

theorem Pricing.mean_diff (h : Pricing N u v t P) :
    |expectation P (statistic t) - signedBase N u v t| ≤
      tariff t / N * (baseTotal N u v t * polyWeight t) := by
  rw [single_exact,signedBase]
  refine relative_error _ _ _ (div_nonneg (tariff_pos t).le (Nat.cast_nonneg _))
    (fun _ ha => (h.single ha).signed _) ?_
  rw [baseTotal,sum_mul]
  refine sum_le_sum fun a ha => ?_
  rw [abs_mul,abs_of_nonneg (base_nonneg _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (weight_bound (one_row ha).2) (base_nonneg _ _ _ _)

theorem Pricing.pair_diff (h : Pricing N u v t P) {K : Kind n} (hk : localKind K) :
    |expectation P (fun p => cross t p (K p)) - signedBoth N u v t K| ≤
      tariff t / N * (bothTotal N u v t K * polyWeight t ^ 2) := by
  rw [pair_exact P t hk,signedBoth]
  refine relative_error _ _ _ (div_nonneg (tariff_pos t).le (Nat.cast_nonneg _))
    (fun _ ha => (h.pair ha).signed _) ?_
  rw [bothTotal,sum_mul]
  refine sum_le_sum fun a ha => ?_
  rw [abs_mul,abs_of_nonneg (h.pair ha).nonneg]
  exact mul_le_mul_of_nonneg_left (joint_value_bound ha) (h.pair ha).nonneg

theorem signedBase_bound :
    |signedBase N u v t| ≤ baseTotal N u v t * polyWeight t := by
  rw [baseTotal,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
  rw [abs_mul,abs_of_nonneg (base_nonneg _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (weight_bound (one_row ha).2) (base_nonneg _ _ _ _)

theorem disjoint_diff (C : Chart F n N) (hn : 0 < N)
    (h : Pricing N C.source C.target t P) :
    |expectation P (fun p => cross t p (apart p)) -
      (signedBase N C.source C.target t)^2| ≤
       (tariff t + (t:ℝ)^2) / N * ((baseTotal N C.source C.target t)^2 * polyWeight t ^ 2) := by
  have hv := h.pair_diff apart_local
  have hx := div_nonneg (tariff_pos t).le (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  have hc := hv.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right separate_le (sq_nonneg _)) hx)
  have hl : lost N C.source C.target t ≤ (t:ℝ)^2 *
      (baseTotal N C.source C.target t)^2 / N := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact lost_bound C t
  refine (abs_sub_le _ _ _).trans ((add_le_add hc
    (separate_error.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _)))).trans ?_)
  exact le_of_eq (by ring)

def unsignedCost (N : ℕ) (u v : Inverse.Stub n 9 → Fin b) (t : ℕ) :=
  (1 + tariff t / N) * (baseTotal N u v t + bothTotal N u v t high) +
    ((3 * tariff t + (t:ℝ)^2) / N) * (baseTotal N u v t)^2 +
      tariff t / N * bothTotal N u v t critical

theorem table_variance (C : Chart F n N) (hn : 0 < N)
    (h : Pricing N C.source C.target t P) :
    variance P t ≤ unsignedCost N C.source C.target t * polyWeight t ^ 2 +
      signedBoth N C.source C.target t critical := by
  let m := signedBase N C.source C.target t
  have hw := poly_nonneg t
  have ha := total_nonneg N C.source C.target t
  have hd := tariff_pos t
  have hx : -(m*(expectation P (statistic t) - m)) ≤
      (baseTotal N C.source C.target t * polyWeight t) *
      (tariff t / N * (baseTotal N C.source C.target t * polyWeight t)) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul signedBase_bound h.mean_diff (abs_nonneg _) (mul_nonneg ha hw)
  refine (compare_center P t m).trans ?_
  rw [shifted]
  have hcount := mul_le_mul_of_nonneg_right h.count_bound (sq_nonneg (polyWeight t))
  have hsep := (abs_le.mp (disjoint_diff C hn h)).2
  have hcrit := (abs_le.mp (h.pair_diff critical_local)).2
  unfold unsignedCost
  unfold m at hx ⊢
  simp only [div_eq_mul_inv] at hx hcount hsep hcrit ⊢
  linarith only [raw_moment P t,hx,hcount,hsep,hcrit]

theorem canonical_chart (F : Base 9) (hF : F.order = 48) (N : ℕ) :
    ∃ C : Chart F (sheets N) N, canonical F (by decide) (sheets N) = C.law := by
  have hf : admissible F (sheets N) := ⟨N,by rw [sheets,hF]; omega⟩
  have hu (j : ℕ) (he : 2 * sheets N = F.order * j) : j = N := by
    rw [sheets,hF] at he
    omega
  have he' : hf.choose = N := hu _ hf.choose_spec
  have hx : ∀ (k : ℕ) (C : Chart F (sheets N) k), k = N →
      ∃ B : Chart F (sheets N) N, C.law = B.law := by
    rintro _ C rfl
    exact ⟨C,rfl⟩
  rw [canonical,dif_pos hf]
  exact hx _ _ he'

theorem nine_table_variance (F : Base 9) (hF : F.order = 48) :
    ∀ᶠ N in Filter.atTop, ∃ C : Chart F (sheets N) N,
      canonical F (by decide) (sheets N) = C.law ∧
      variance (beforeNine F N) (order N) ≤
        unsignedCost N C.source C.target (order N) * polyWeight (order N)^2 +
          signedBoth N C.source C.target (order N) critical := by
  filter_upwards [window_small,Filter.eventually_gt_atTop 0] with N hn hp
  obtain ⟨C,he⟩ := canonical_chart F hF N
  refine ⟨C,he,table_variance C hp ?_⟩
  rw [beforeNine,rawNine,he]
  intro p s hs
  exact (local_estimate C.uniform p hs hn.1 hn.2).mono (by
    rw [loss,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Nat.cast_nonneg _))

end Virial.RandomMatching.Bicycle
