import Virial.RandomExcessSum

/-! Uniform finite excess and bias bounds. -/
noncomputable section
open Finset
namespace Virial.RandomMatching.Excess

variable {n r e : ℕ}

private theorem even_sq {x d R z : ℝ} (hx : 0 ≤ x) (hd : d ≤ R) (hr : 0 ≤ R)
    (hz : 0 ≤ z) (hz' : z ≤ 1/2) (h : x ≤ d + 2*z*R) :
    x^2 - d^2 ≤ 6*z*R^2 := by
  have hi := pow_le_pow_left₀ hx h 2
  have hj := mul_le_mul_of_nonneg_right hd (show 0 ≤ 4*z*R by positivity)
  have hk := mul_le_mul_of_nonneg_right hz' (show 0 ≤ 4*z*R^2 by positivity)
  linarith only [hi,hj,hk]

theorem excess_bound (hr : 3 ≤ r) (hn : 0 < n) (he : e ≤ n)
    (hz : (e:ℝ)^2/n ≤ 1/2) (hu : loss n r e ≤ 1/2) :
    excessMass n r e ≤ 12 * loss n r e * ((r:ℝ)-1)^e := by
  let R := doubleLead n r (e/2)
  let C := ((n*r).choose e : ℝ)
  have hx : 0 ≤ rowMass n r e := sum_nonneg fun _ _ => abs_nonneg _
  have hl : 0 ≤ loss n r e := by unfold loss; positivity
  have hp : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hq : 0 < (r:ℝ)-1 := by linarith
  have hC : 0 ≤ C := by unfold C; positivity
  by_cases h : e = 2*(e/2)
  · have h₁ := even_sq hx (card_doubleSets_le_doubleLead n r e)
      (by unfold doubleLead; positivity) hl hu (row_even hr hn hu h)
    refine (div_le_div_of_nonneg_right h₁ hC).trans ?_
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (doubleLead_even_bound hr hn he hz h)
      (by positivity : 0 ≤ 6 * loss n r e)).trans_eq (by ring)
  · have ho : e = 2*(e/2)+1 := by omega
    have h₁ := (sub_le_self ((rowMass n r e)^2)
      (sq_nonneg ((doubleSets n r e).card:ℝ))).trans
        (pow_le_pow_left₀ hx (row_odd hr hn hu ho) 2)
    refine (div_le_div_of_nonneg_right h₁ hC).trans ?_
    calc
      _ = (2 * (2 * (e:ℝ) * r))^2 * (R^2/C) := by unfold R; ring
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left (doubleLead_odd_bound hr hn he hz ho)
          (sq_nonneg (2 * (2 * (e:ℝ) * r)))).trans ?_
        calc
          _ = 8 * loss n r e * ((r:ℝ)-1)^e := by unfold loss; ring
          _ ≤ _ := by gcongr; norm_num

theorem finite_excess (hr : 3 ≤ r) (hn : 0 < n) (he : e ≤ n)
    (hz : (e:ℝ)^2/n ≤ 1/2) (hu : loss n r e ≤ 1/2) :
    pairAvg (fun p : Pairing n r => ((exceptionalPairs p e).card:ℝ)) ≤
        12 * loss n r e * ((r:ℝ)-1)^e ∧
    |PowerSeries.coeff e (recoverMean n r) - occSeries r e| ≤
        (12 * loss n r e + 2*((e:ℝ)^2 / n)) * ((r:ℝ)-1)^e := by
  obtain ⟨h₁,h₂⟩ := excess_controls n e hr
  have hh := excess_bound hr hn he hz hu
  refine ⟨h₁.trans hh,?_⟩
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (h₂.trans hh) (double_mean_error hr hn he hz))

end Virial.RandomMatching.Excess
