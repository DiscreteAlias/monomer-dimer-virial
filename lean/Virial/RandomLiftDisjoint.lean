import Virial.RandomLiftFree
import Virial.RandomLiftMoments

/-! A uniform relative bound for two disjoint prescriptions. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation Stein Forcing

variable {n r k : ℕ} {P : Law (Pairing n r)} {A : ℝ} {p : Pairing n r}
  {s t : EdgeSet n r}

theorem step_ineq {f g z a b J H : ℝ} (hf : 0 < f) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : 0 ≤ z) (hfz : b ≤ f*z) (hfg : f ≤ g+b) (h : a*z ≤ 1) (hJ : 0 ≤ J)
    (ih : (1-a*z)*(g*J) ≤ f*H) : (1-(a+1)*z)*J ≤ H := by
  have he : f*(1-(a+1)*z) ≤ g*(1-a*z) := by
    have h₁ := mul_le_mul_of_nonneg_right (show f-b ≤ g by linarith) (sub_nonneg.mpr h)
    nlinarith [mul_nonneg hb (mul_nonneg ha hz)]
  apply le_of_mul_le_mul_left _ hf
  linarith [mul_le_mul_of_nonneg_right he hJ]


theorem weight_low (hP : Blocks P A) (hn : 0 < (n:ℝ)) (hA : 0 ≤ A)
    (hp : P.mass p ≠ 0) (hd : Disjoint s t) (hk : A * s.card ≤ (n:ℝ))
    (hsmall : (s.card:ℝ) * ((A/n)*t.card) ≤ 1) :
    (1 - (s.card:ℝ) * ((A/n)*t.card)) * weight P p (s ∪ t) ≤
      weight P p s * weight P p t := by
  obtain ⟨D,u,v,w,hb,he⟩ := hP
  have ht : ∀ a, v (p a) = u a := by
    by_contra hz
    exact hp ((he p).trans (if_neg hz))
  induction s using Finset.induction_on with
  | empty =>
    have h₁ : weight P p ∅ = 1 := by
      simp [weight,prob,expectation,word_fits_iff,total]
    simp [h₁]
  | @insert x s hx ih =>
    obtain ⟨hxt,hd'⟩ := disjoint_insert_left.mp hd
    have hx' : x ∉ s ∪ t := by simp [hx,hxt]
    rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one] at hk hsmall ⊢
    let z : ℝ := (A/n)*t.card
    have hz : 0 ≤ z := by unfold z; positivity
    have hs : A * s.card ≤ (n:ℝ) := by linarith
    have hsz : (s.card:ℝ)*z ≤ 1 := by unfold z at *; linarith
    have hf := free_large hA hs hb x p
    have hf' : 0 < ((free v p s x).card:ℝ) := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos hA h]
    have h₀ : (t.card:ℝ) ≤ ((free v p s x).card:ℝ)*z := by
      unfold z
      rw [← mul_assoc,← mul_div_assoc]
      apply le_mul_of_one_le_left (by positivity)
      rw [le_div_iff₀ hn,one_mul,mul_comm]
      exact hf
    rw [insert_union]
    refine step_ineq hf' (Nat.cast_nonneg _) (Nat.cast_nonneg _) hz h₀ (free_diff p v x s t)
      hsz (nonneg _ _) ?_
    rw [weight_step he ht hx',← mul_assoc _ (weight _ _ _) _,weight_step he ht hx]
    exact ih hd' hs hsz

end Virial.RandomMatching.Inverse.Lift
