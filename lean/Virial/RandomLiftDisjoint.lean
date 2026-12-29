import Virial.RandomLiftFree
import Virial.RandomLiftLoss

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


def factor (n k : ℕ) (A : ℝ) : ℝ := k * ((A/n)*k)

theorem weight_upper (hP : Blocks P A) (hn : 0 < (n:ℝ)) (hA : 0 ≤ A)
    (hp : P.mass p ≠ 0) (hd : Disjoint s t) (hs : s.card ≤ k) (ht : t.card ≤ k)
    (hk : A * k ≤ (n:ℝ)) (hsmall : factor n k A ≤ 1/2) :
    weight P p (s ∪ t) ≤ (1 + 2 * factor n k A) * (weight P p s * weight P p t) := by
  have he : (s.card:ℝ)*((A/n)*t.card) ≤ factor n k A :=
    mul_le_mul (Nat.cast_le.mpr hs)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (by positivity)) (by positivity) (by positivity)
  have hh := weight_low hP hn hA hp hd
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) hA).trans hk) (by linarith)
  have hz : 0 ≤ factor n k A := by unfold factor; positivity
  have hu : 1 ≤ (1 + 2*factor n k A) * (1 - (s.card:ℝ)*((A/n)*t.card)) := by
    nlinarith [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1 + 2*factor n k A)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1 + 2*factor n k A))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (nonneg _ _) hu

def keys (a : Prescription n r) := (a.map Prod.fst).toFinset
theorem keys_word (p : Pairing n r) (s : EdgeSet n r) : keys (word p s) = s := by
  simp [keys,word,List.map_map,Function.comp_def]

def both (a b : Prescription n r) (p : Pairing n r) :=
  Fits a p ∧ Fits b p ∧ Disjoint (keys a) (keys b)

def joint (P : Law (Pairing n r)) (a b : Prescription n r) :=
  expectation P (fun p => if both a b p then 1 else 0)

theorem joint_le (hP : Blocks P A) (hn : 0 < (n:ℝ)) (hA : 0 ≤ A)
    {a b : Prescription n r} (hs : (keys a).card ≤ k) (ht : (keys b).card ≤ k)
    (hk : A * k ≤ (n:ℝ)) (hsmall : factor n k A ≤ 1/2)
    (ha : ∃ p s, a = word p s) (hb : ∃ p t, b = word p t) :
    joint P a b ≤ (1+2 * factor n k A) * (prob P a * prob P b) := by
  by_cases h : ∃ p, P.mass p ≠ 0 ∧ both a b p
  · obtain ⟨p,hp,hf,hg,hd⟩ := h
    obtain ⟨q,s,rfl⟩ := ha
    obtain ⟨z,t,rfl⟩ := hb
    simp only [word_eq_of_fits hf,word_eq_of_fits hg] at hs ht hd ⊢
    rw [keys_word] at hs ht
    rw [keys_word,keys_word] at hd
    have he : joint P (word p s) (word p t) = weight P p (s ∪ t) := by
      unfold joint weight prob
      congr 1
      funext y
      simp only [both,keys_word,hd,and_true,word_fits_iff,Finset.forall_mem_union]
    rw [he]
    exact weight_upper hP hn hA hp hd hs ht hk hsmall
  · have he : joint P a b = 0 := by
      refine sum_eq_zero fun q _ => ?_
      by_cases hq : P.mass q = 0
      · simp [hq]
      · simp only [if_neg (show ¬both a b q from fun hh => h ⟨q,hq,hh⟩),mul_zero]
    rw [he]
    have hz : 0 ≤ factor n k A := by unfold factor; positivity
    exact mul_nonneg (by positivity) (mul_nonneg (nonneg _ _) (nonneg _ _))



variable {m : ℕ}

theorem apart_sum (i j : Fin m) (p : Pairing n r) :
    apart (circuits p (lengthOf i)) (circuits p (lengthOf j)) =
      ∑ a ∈ words n r i, ∑ b ∈ words n r j, if both a b p then (1:ℝ) else 0 := by
  have he (a) : (∑ b ∈ words n r j, if both a b p then (1:ℝ) else 0) =
      if Fits a p then (∑ b ∈ (words n r j).filter (fun b => Fits b p),
        if Disjoint (keys a) (keys b) then (1:ℝ) else 0) else 0 := by
    by_cases h : Fits a p
    · rw [if_pos h,sum_filter]
      simp only [both,h,true_and,ite_and]
    · simp [h,both]
  rw [sum_congr rfl (fun a _ => he a),← sum_filter,apart,← sum_boole,sum_product]
  simp only [words, realized_patterns,sum_image (word_injective p).injOn, keys_word]
  rfl

theorem apart_mean (hP : Blocks P A) (hn : 0 < (n:ℝ)) (hA : 0 ≤ A)
    (hk : A * (↑(2*m) : ℝ) ≤ n) (hsmall : factor n (2*m) A ≤ 1/2) (i j : Fin m) :
    expectation P (fun p => apart (circuits p (lengthOf i)) (circuits p (lengthOf j))) ≤
      (1+2 * factor n (2*m) A) * (mean P i * mean P j) := by
  have he : expectation P (fun p => apart (circuits p (lengthOf i)) (circuits p (lengthOf j))) =
      ∑ a ∈ words n r i, ∑ b ∈ words n r j, joint P a b := by
    simp only [expectation,apart_sum,mul_sum,joint]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he,mean,mean,sum_mul,mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨p,s,hs,rfl⟩ := mem_circuitPatterns.mp ha
  obtain ⟨q,t,ht,rfl⟩ := mem_circuitPatterns.mp hb
  refine joint_le hP hn hA ?_ ?_ hk hsmall ⟨_,_,rfl⟩ ⟨_,_,rfl⟩
  · rw [keys_word,(mem_circuits.mp hs).1]
    exact len_le i
  · rw [keys_word,(mem_circuits.mp ht).1]
    exact len_le j


end Virial.RandomMatching.Inverse.Lift
