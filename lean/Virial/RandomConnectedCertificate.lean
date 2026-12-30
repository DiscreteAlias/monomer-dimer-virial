import Virial.RandomConnectedPrices
import Virial.RandomConnectedPieces

/-!
# A deterministic sufficient test for the two local extension inequalities

The input is now a sum of reciprocal class sizes for allowable unions.
There are no coupling expectations in the test. A uniform estimate of
these sums for the desired family of masks is a separate obligation.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}

namespace Residual

variable {d k : ℕ} {u v : Stub n r → Fin d} {a : Prescription n r}
  {U : EdgeSet n r} {j : Fin m} {w c B : ℝ}

def singles (u v : Stub n r → Fin d) (a : Prescription n r) (U : EdgeSet n r) (j : Fin m) :=
  ∑ e ∈ nearby U j, price u v a e

def doubles (u v : Stub n r → Fin d) (a : Prescription n r) (U : EdgeSet n r) (j : Fin m) :=
  ∑ e ∈ nearby U j, ∑ f ∈ nearby U j, price u v a (e ++ f)

def cost (u v : Stub n r → Fin d) (a : Prescription n r) (U : EdgeSet n r)
    (j : Fin m) (c δ : ℝ) :=
  (1+2*δ) * doubles u v a U j - 2*c*((1-δ) * singles u v a U j) + c^2

theorem nearby_length {e : Prescription n r} (h : e ∈ nearby U j) :
    (sources e).card = lengthOf j := by
  obtain ⟨p,s,hs,rfl⟩ := mem_circuitPatterns.mp (mem_filter.mp h).1
  rw [sources_word]
  exact (mem_circuits.mp hs).1

theorem square_from_prices (hA : 0 ≤ A) (hn : 0 < n)
    (hw : ∀ p, P.mass p = if ∀ x, v (p x) = u x then w else 0)
    (hv : Noise.large v A) (hk : (sources a).card + (lengthOf j + lengthOf j) ≤ k)
    (ha : A*k ≤ (n:ℝ)) (hf : k*(A/n*k) ≤ (1:ℝ)/2)
    (hp : 0 < prob P a) (hc : 0 ≤ c) (h : cost u v a U j c (k*(A/n*k)) ≤ B) :
    squareCost P a U j c ≤ B := by
  let δ := k*(A/n*k)
  have h1 : (1-δ) * (prob P a * singles u v a U j) ≤ extensions P a U j := by
    simp only [singles,extensions,mul_sum]
    refine sum_le_sum fun e he => ?_
    have he' : (sources (a ++ e)).card ≤ k := by
      rw [sources_append]
      apply (card_union_le _ _).trans
      rw [nearby_length he]
      omega
    exact (price_bound hA hn hw hv he' ha hf).1
  have h2 : doubleExtensions P a U j ≤ (1+2*δ) * (prob P a * doubles u v a U j) := by
    simp only [doubles,doubleExtensions,mul_sum]
    refine sum_le_sum fun e he => sum_le_sum fun f h' => ?_
    have he' : (sources (a ++ (e ++ f))).card ≤ k := by
      rw [sources_append,sources_append]
      refine (card_union_le _ _).trans ((Nat.add_le_add le_rfl (card_union_le _ _)).trans ?_)
      rw [nearby_length he,nearby_length h']
      exact hk
    exact (price_bound hA hn hw hv he' ha hf).2
  have hP : Blocks P A := ⟨d,u,v,w,hv,hw⟩
  apply le_of_mul_le_mul_left _ hp
  rw [square_reading hP,centeredBill]
  change cost u v a U j c δ ≤ B at h
  unfold cost at h
  linarith only [h2,mul_le_mul_of_nonneg_left h1 hc,mul_le_mul_of_nonneg_left h hp.le]

theorem reading_from_prices (hA : 0 ≤ A) (hn : 0 < n)
    (hw : ∀ p, P.mass p = if ∀ x, v (p x) = u x then w else 0)
    (hv : Noise.large v A) (hk : (sources a).card + (lengthOf j + lengthOf j) ≤ k)
    (ha : A*k ≤ (n:ℝ)) (hf : k*(A/n*k) ≤ (1:ℝ)/2)
    (hp : 0 < prob P a) (hc : 0 ≤ c) (h : cost u v a U j c (k*(A/n*k)) ≤ B) :
    ReadingBound P a U j c B := by
  have hP : Blocks P A := ⟨d,u,v,w,hv,hw⟩
  exact ReadingBound.of_square hP hp (square_from_prices hA hn hw hv hk ha hf hp hc h)

/-- This condition on a mask and a planting quantifies only over typed
bijections. All its costs are sums of replacement products. -/
def Priced (u v : Stub n r → Fin d) (q : Pairing n r) (s : EdgeSet n r)
    (i j : Fin m) (b C δ : ℝ) : Prop :=
  ∀ p : Pairing n r, (∀ x, v (p x) = u x) →
    cost u v (recordPairs q s p) (queried q s p) j (oldCenter (lengthOf i) b) δ ≤
      allowance s q p b C ∧
    cost u v (rewiredPairs q s p) (queried q s p) j
      (newCenter (lengthOf i) (min (lengthOf i) (lengthOf j) - 1) b +
        if j = i then 1 else 0) δ ≤ allowance s q p b C

theorem enumerated_of_priced {s : EdgeSet n r} {q : Pairing n r} {i : Fin m} {b C : ℝ}
    (hA : 0 ≤ A) (hn : 0 < n)
    (hw : ∀ p, P.mass p = if ∀ x, v (p x) = u x then w else 0)
    (hv : Noise.large v A) (hk : 2*s.card + (lengthOf j + lengthOf j) ≤ k)
    (ha : A*k ≤ (n:ℝ)) (hf : k*(A/n*k) ≤ (1:ℝ)/2)
    (hp : 0 < prob P (word q s)) (hb : 0 ≤ b)
    (h : Priced u v q s i j b C (k*(A/n*k))) :
    Enumerated P q s i j b C := by
  intro p hpos
  have ht : ∀ x, v (p x) = u x := by
    by_contra ht'
    rw [hw,if_neg ht'] at hpos
    exact lt_irrefl _ hpos
  have hP : Blocks P A := ⟨d,u,v,w,hv,hw⟩
  have h0 := prob_record_pos hpos q s
  have h1 := h0
  rw [transport_probability hP hpos hp] at h1
  have hs := (Nat.add_le_add (query_card q p s) le_rfl).trans hk
  have hkt (z : Pairing n r) :
      (sources (word z (queried q s p))).card + (lengthOf j + lengthOf j) ≤ k := by
    rw [sources_word]
    exact hs
  constructor
  · refine reading_from_prices hA hn hw hv (hkt p) ha hf h0 ?_ (h p ht).1
    unfold oldCenter starMass
    norm_num
    <;> positivity
  · refine reading_from_prices hA hn hw hv (hkt (force (word q s) p)) ha hf h1 ?_ (h p ht).2
    unfold newCenter cycleMass
    split <;> positivity

/-- No enumeration bound is assumed. For any nonnegative transcript
center this is an explicit finite second-moment inequality with only
the flat block law and class size conditions. -/
theorem finite_jump {s : EdgeSet n r} {q : Pairing n r} {i : Fin m}
    (hA : 0 ≤ A) (hn : 0 < n)
    (hw : ∀ p, P.mass p = if ∀ x, v (p x) = u x then w else 0)
    (hv : Noise.large v A) (hk : 2*s.card + (lengthOf j + lengthOf j) ≤ k)
    (ha : A*k ≤ (n:ℝ)) (hf : k*(A/n*k) ≤ (1:ℝ)/2)
    (hp : 0 < prob P (word q s)) (center : Pairing n r → ℝ) (hc : ∀ p, 0 ≤ center p) :
    expectation P (fun p => jump i j (word q s) p ^ 2) ≤
    w * ∑ p ∈ types u v, 2 *
      (cost u v (recordPairs q s p) (queried q s p) j (center p) (k*(A/n*k)) +
       cost u v (rewiredPairs q s p) (queried q s p) j
        (center p + if j = i then 1 else 0) (k*(A/n*k))) := by
  have hP : Blocks P A := ⟨d,u,v,w,hv,hw⟩
  refine (jump_second hP hp i j center).trans ?_
  rw [expectation_types hw]
  have hw0 : 0 < w := by
    obtain ⟨p,hpos⟩ := Noise.atom P
    rw [hw] at hpos
    split at hpos
    · exact hpos
    · exact (lt_irrefl _ hpos).elim
  apply mul_le_mul_of_nonneg_left _ hw0.le
  refine sum_le_sum fun p ht => ?_
  have hpos : 0 < P.mass p := by rw [hw,if_pos (typed.mp ht)]; exact hw0
  have h0 := prob_record_pos hpos q s
  have h1 := h0
  rw [transport_probability hP hpos hp] at h1
  have hkt (z : Pairing n r) :
      (sources (word z (queried q s p))).card + (lengthOf j + lengthOf j) ≤ k := by
    rw [sources_word]
    exact (Nat.add_le_add (query_card q p s) le_rfl).trans hk
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  exact add_le_add
    (square_from_prices hA hn hw hv (hkt p) ha hf h0 (hc p) le_rfl)
    (square_from_prices hA hn hw hv (hkt (force (word q s) p)) ha hf h1
      (add_nonneg (hc p) (by split <;> norm_num)) le_rfl)

/-- The logarithmic-window specialization. The remaining hypothesis
on cycle sums is Priced. It has no reference to the law P. -/
theorem window_jump {s : EdgeSet n r} {q : Pairing n r} {i : Fin m} {h : ℕ} {C : ℝ}
    (hA : 0 ≤ A) (hn : 0 < n) (hC : 0 ≤ C)
    (hw : ∀ p, P.mass p = if ∀ x, v (p x) = u x then w else 0)
    (hv : Noise.large v A) (hs : s ∈ circuits q (lengthOf i))
    (hk : 2*lengthOf i + (lengthOf j + lengthOf j) ≤ k)
    (ha : A*k ≤ (n:ℝ)) (hf : k*(A/n*k) ≤ (1:ℝ)/2)
    (hsmall : 30 * k * hitRate n r k A ≤ 1)
    (hi : h < lengthOf i) (hj : h < lengthOf j)
    (hx : (2:ℝ)^(lengthOf j) ≤ n * ((2:ℝ)^h)^2)
    (hu : (2:ℝ)^(lengthOf j) ≤ (n:ℝ)^2)
    (hp : 0 < prob P (word q s))
    (he : Priced u v q s i j (2^(lengthOf j)/n) C (k*(A/n*k))) :
    expectation P (fun p => jump i j (word q s) p ^ 2) ≤
      (12*C*(1 + 240*k*(A * (((k+k)*r:ℕ):ℝ))) + 4*(lengthOf i:ℝ)^2) *
        ((2:ℝ)^(lengthOf j)/n) := by
  have hs' := (mem_circuits.mp hs).1
  rw [← hs'] at hk
  have hb : 0 ≤ (2:ℝ)^(lengthOf j)/n := by positivity
  have hpos : 0 < (n:ℝ) := by positivity
  have h0 : 1 ≤ n*((2:ℝ)^(lengthOf j)/n) := by
    rw [mul_div_cancel₀ _ hpos.ne']
    exact one_le_pow₀ (by norm_num)
  have h1 : (2:ℝ)^(lengthOf j)/n ≤ n := by
    rw [div_le_iff₀ hpos, ← sq]
    exact hu
  have hP : Blocks P A := ⟨d,u,v,w,hv,hw⟩
  exact jump_estimate hP hn hA ha (by omega) hsmall hp
    (enumerated_of_priced hA hn hw hv hk ha hf hp hb he)
    hC h0 h1 hb (length_budget hn hi hj hx)

end Residual

end Virial.RandomMatching.Connected
