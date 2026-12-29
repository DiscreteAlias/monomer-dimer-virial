import Virial.RandomBicycleReduction

noncomputable section
open Filter Topology
namespace Virial.RandomMatching.Bicycle.Explore

theorem poly_limit {f : ℕ → ℝ} (h : Poly f) :
    Tendsto (fun t : ℕ => f t * 516 * (49/50:ℝ)^t) atTop (𝓝 0) := by
  obtain ⟨M,k,hm,hs⟩ := h
  have hh := (shifted_decay k).const_mul (M*516)
  rw [mul_zero] at hh
  refine squeeze_zero (fun t => by have := (hs t).1; positivity) (fun t => ?_) hh
  change f t * 516 * _ ≤ M*516 * (((t:ℝ)+1)^k * _)
  linarith only [mul_le_mul_of_nonneg_right (hs t).2 (by positivity : 0 ≤ (516:ℝ)*(49/50)^t)]

theorem sparse_pos (t N : ℕ) : 0 ≤ sparse t N := by rw [sparse_eq]; positivity

theorem residue_limit :
    Tendsto (fun N : ℕ => residue (order N) * sparse (order N) N / signal N ^ 2)
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun N => div_nonneg
    (mul_nonneg (residue_poly.nonneg _) (sparse_pos _ _)) (sq_nonneg _)) ?_
    ((poly_limit residue_poly).comp order_grows)
  filter_upwards [eventually_gt_atTop 0] with N hn
  let t := order N
  let x := rate^t / N
  have h1 : sparse t N ≤ 516 * (49/50:ℝ)^t * x^2 := by rw [sparse_eq]; exact sparse_rates hn
  have h3 : x^2 ≤ (signal N)^2 := by
    change x^2 ≤ (((t+1:ℝ)^2)*x)^2
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (one_le_pow₀ (by simp)))
  rw [div_le_iff₀ (sq_pos_of_pos (signal_pos hn))]
  refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h3
    (by positivity))) (residue_poly.nonneg t)).trans ?_
  exact le_of_eq (by simp only [Function.comp_apply,t,mul_assoc])

end Virial.RandomMatching.Bicycle.Explore
