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

theorem reading_from_prices (hA : 0 ≤ A) (hn : 0 < n)
    (hw : ∀ p, P.mass p = if ∀ x, v (p x) = u x then w else 0)
    (hv : Noise.large v A) (hk : (sources a).card + (lengthOf j + lengthOf j) ≤ k)
    (ha : A*k ≤ (n:ℝ)) (hf : k*(A/n*k) ≤ (1:ℝ)/2)
    (hp : 0 < prob P a) (hc : 0 ≤ c) (h : cost u v a U j c (k*(A/n*k)) ≤ B) :
    ReadingBound P a U j c B := by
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
  apply ReadingBound.of_square hP hp
  apply le_of_mul_le_mul_left _ hp
  rw [square_reading hP,centeredBill]
  change cost u v a U j c δ ≤ B at h
  unfold cost at h
  linarith only [h2,mul_le_mul_of_nonneg_left h1 hc,mul_le_mul_of_nonneg_left h hp.le]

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

end Residual

end Virial.RandomMatching.Connected
