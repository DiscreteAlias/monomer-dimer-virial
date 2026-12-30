import Virial.RandomConnectedCertificate

/-!
# The loss from replacing the true residual law by legal union prices

In the other direction the deterministic cost is controlled by the
conditional centered moment plus a term proportional to delta times
the squared center. This also permits direct proofs from path dissections.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}

namespace Residual
variable {d k : ℕ} {u v : Stub n r → Fin d} {a : Prescription n r}
  {U : EdgeSet n r} {j : Fin m} {w c : ℝ}

private theorem slack_algebra {δ p m z s t c : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1/2)
    (hc : 0 ≤ c) (hm : 0 ≤ m) (hz : 0 ≤ z)
    (h₁ : m ≤ (1+2*δ) * (p*s)) (h₂ : (1-δ) * (p*t) ≤ z)
    (hv : ∀ x : ℝ, 0 ≤ z - 2*x*m + x^2*p) :
    p * ((1+2*δ)*t - 2*c*((1-δ)*s) + c^2) ≤
      (1+18*δ)*(z - 2*c*m + c^2*p) + 21*δ*c^2*p := by
  have h0 : 0 < 1-δ := by linarith
  have h3 : 0 < 1+2*δ := by positivity
  have hx : (1-3*δ)*m ≤ (1-δ)*(p*s) := by
    apply le_of_mul_le_mul_left _ h3
    linarith only [mul_le_mul_of_nonneg_left h₁ h0.le,
      mul_nonneg (sq_nonneg δ) hm]
  have hy : (1+2*δ)*(p*t) ≤ (1+6*δ)*z := by
    apply le_of_mul_le_mul_left _ h0
    linarith only [mul_le_mul_of_nonneg_left h₂ h3.le,
      mul_nonneg (mul_nonneg hd (show 0 ≤ 1-2*δ by linarith)) hz]
  linarith only [mul_le_mul_of_nonneg_left hx hc,hy,
    mul_nonneg hd (hv c),mul_nonneg hd (hv (2*c))]

theorem price_slack (hA : 0 ≤ A) (hn : 0 < n)
    (hw : ∀ p, P.mass p = if ∀ x, v (p x) = u x then w else 0)
    (hv : Noise.large v A) (hk : (sources a).card + (lengthOf j + lengthOf j) ≤ k)
    (ha : A*k ≤ (n:ℝ)) (hf : k*(A/n*k) ≤ (1:ℝ)/2)
    (hp : 0 < prob P a) (hc : 0 ≤ c) :
    cost u v a U j c (k*(A/n*k)) ≤
      (1+18*(k*(A/n*k)))*squareCost P a U j c + 21*(k*(A/n*k))*c^2 := by
  let δ := k*(A/n*k)
  have h1 : extensions P a U j ≤ (1+2*δ) * (prob P a * singles u v a U j) := by
    simp only [singles,extensions,mul_sum]
    refine sum_le_sum fun e he => ?_
    have he' : (sources (a ++ e)).card ≤ k := by
      rw [sources_append]
      apply (card_union_le _ _).trans
      rw [nearby_length he]
      omega
    exact (price_bound hA hn hw hv he' ha hf).2
  have h2 : (1-δ) * (prob P a * doubles u v a U j) ≤ doubleExtensions P a U j := by
    simp only [doubles,doubleExtensions,mul_sum]
    refine sum_le_sum fun e he => sum_le_sum fun f h' => ?_
    have he' : (sources (a ++ (e ++ f))).card ≤ k := by
      rw [sources_append,sources_append]
      refine (card_union_le _ _).trans ((Nat.add_le_add le_rfl (card_union_le _ _)).trans ?_)
      rw [nearby_length he,nearby_length h']
      exact hk
    exact (price_bound hA hn hw hv he' ha hf).1
  have hP : Blocks P A := ⟨d,u,v,w,hv,hw⟩
  have hm : 0 ≤ extensions P a U j := sum_nonneg fun _ _ => Lift.nonneg _ _
  have hz : 0 ≤ doubleExtensions P a U j :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Lift.nonneg _ _
  have hs (x : ℝ) : 0 ≤ centeredBill P a U j x := by
    rw [← square_reading hP]
    exact mul_nonneg hp.le (sum_nonneg fun p _ => mul_nonneg (P.nonneg p) (sq_nonneg _))
  have hj := slack_algebra (show 0 ≤ δ by unfold δ; positivity) hf hc hm hz h1 h2 hs
  apply le_of_mul_le_mul_left _ hp
  conv_rhs =>
    rw [mul_add,mul_left_comm (prob P a) (1+18*(k*(A/n*k))),square_reading hP,
      mul_comm (prob P a) (21*(k*(A/n*k))*c^2)]
  exact hj

theorem scale_slack {b : ℝ} {I : ℕ} (hA : 0 ≤ A) (hn : 0 < n)
    (hb : 1 ≤ n*b) (hb' : b ≤ n) (hb0 : 0 ≤ b)
    (hc : c^2 ≤ (I:ℝ)^2*b^2/2 + 2) :
    (k*(A/n*k))*c^2 ≤ A*(k:ℝ)^2*((I:ℝ)^2/2+2)*b := by
  have he : c^2 ≤ (n:ℝ)*((I:ℝ)^2/2+2)*b := by
    linarith only [hc,hb,mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hb' hb0) (sq_nonneg (I:ℝ))]
  refine (mul_le_mul_of_nonneg_left he (show 0 ≤ (k:ℝ)*(A/n*k) by positivity)).trans_eq ?_
  field_simp
  ring

end Residual

end Virial.RandomMatching.Connected
