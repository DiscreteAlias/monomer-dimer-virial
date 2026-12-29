import Virial.RandomNoiseCondition

/-! Uniform incidence bounds and decoder cost after conditioning on simplicity. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r k : ℕ} {A U b : ℝ} {P : Law (Pairing n r)}

def simpleLaw (P : Law (Pairing n r)) : Law (Pairing n r) :=
  if h : 0 < eventMass P (simples n r) then condition P _ h else P

theorem simpleLaw_simple (h : 0 < eventMass P (simples n r)) : simple (simpleLaw P) := by
  intro p hp
  by_contra hn
  apply hp
  rw [simpleLaw,dif_pos h]
  simp [condition,simples,Set.indicator,hn]

theorem image_transfer (hA : 0 ≤ A) (hb : 0 < b) (hb' : b ≤ 1)
    (hp : b ≤ eventMass P (simples n r)) (hi : ImageBound P A k) :
    ImageBound (simpleLaw P) (A/b) k := by
  intro s t he hk
  by_cases hz : s.card = 0
  · simpa only [hz,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one] using
      prob_le (simpleLaw P) {p | s.image p = t}
  have hv := hb.trans_le hp
  rw [simpleLaw,dif_pos hv]
  refine (condition_le _ _ _ _).trans ?_
  refine (div_le_div_of_nonneg_right (hi s t he hk) hv.le).trans
    ((div_le_div_of_nonneg_left (by positivity) hb hp).trans ?_)
  conv_rhs => rw [show A/b/n = (A/n)/b by ring,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    ((pow_le_pow_of_le_one hb.le hb' (show 1 ≤ s.card by omega)).trans_eq (pow_one _))

theorem clean_small (hA : 0 ≤ A) (hs : simple P) (hi : ImageBound P A (2*k))
    (h : Budget n r k A U) : failClean P k ≤ 28*U^7/n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.hn
  have hu := h.pos
  have hk : 2*k ≤ 4*k := by omega
  have hx := clean_bound h.hn hA hi (hk.trans h.order_le) hs
  refine (eventMass_mono _ ?_).trans (hx.trans ?_)
  · intro p hp hh
    exact hp ⟨hh.1,fun j hj => hh.2 j (by omega)⟩
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hn.le
  have hbase := zero_le_one.trans (one_base r hA)
  refine (mul_le_mul (h.size_le _ hk) ((pow_le_pow_right₀ (one_base r hA) hk).trans h.grow)
     (by positivity) hu.le).trans ?_
  rw [← sq]
  linarith [pow_le_pow_right₀ h.one (by decide : 2 ≤ 7),show 0 ≤ U^7 by positivity]

theorem price_small {S : ℝ} (hA : 0 ≤ A) (hS : 1 ≤ S) (hle : S ≤ A)
    (h : Budget n r k A U) (hx : scale n r k ≤ (k:ℝ)/n) (hy : 0 ≤ scale n r k) :
    price S n r k (k/2) ≤ 28*U^7/n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.hn
  have hu := h.pos
  have hs : 0 ≤ S := by linarith
  have hb : S ≤ base r A := by
    have ht : (1:ℝ) ≤ 2^r * 2^r := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    unfold base
    linarith [mul_le_mul_of_nonneg_right ht hA]
  have hg : S^(2*(k/2)) ≤ U :=
    ((pow_le_pow_left₀ hs hb _).trans (pow_le_pow_right₀ (one_base r hA)
      (show 2*(k/2) ≤ 4*k by omega))).trans h.grow
  refine (mul_le_mul hg (mul_le_mul (hle.trans h.types) hx hy hu.le)
    (mul_nonneg hs hy) hu.le).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hn.le
  have ht := h.size_le k (by omega)
  nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ U^2 by positivity),
    pow_le_pow_right₀ h.one (by decide : 3 ≤ 7),show 0 ≤ U^7 by positivity]

end Virial.RandomMatching.Inverse.Noise
