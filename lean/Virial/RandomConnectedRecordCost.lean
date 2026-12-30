import Virial.RandomConnectedComparison
import Virial.RandomConnectedCycleRates

/-!
# Actual cubic bills at the physical length for either prescribed transcript
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

open Search
variable {n k m : ℕ} {p w : Pairing n 3} {s U : EdgeSet n 3} {P : Law (Pairing n 3)}
  {A : ℝ} {i j : Fin m}

def intensity (A : ℝ) (k j : ℕ) := (j:ℝ)*(A*k)

def level (A : ℝ) (k j : ℕ) := (k:ℝ)*intensity A k j

def irregularCost (A : ℝ) (k j : ℕ) :=
  4*(4+1+4*level A k j*(2+level A k j))

def manyCost (A : ℝ) (k j : ℕ) :=
  8*level A k j*(2+level A k j*intensity A k j)

theorem word_domain (p : Pairing n 3) (U : EdgeSet n 3) : known false (word p U) = U := by
  ext x
  simp [known,word,start]

theorem word_size (p : Pairing n 3) (U : EdgeSet n 3) : (word p U).length = U.card := by
  simp [word]

variable {d : ℕ} (hP : Blocks P A) (hn : 0 < n) (hA : 0 ≤ A)
  (hk : A*k ≤ n) (hb : 3*(U.card+2*lengthOf j) ≤ k)
  (hz : 2*((lengthOf j:ℝ)*(A*k/n)) ≤ 1/2) (ha : 0 < prob P (word p U))
include hP hn hA hk hb hz ha

theorem irregular_word (hd : coded p U (1+d)) {c : ℝ} (hc : c^2 ≤ 1) :
    squareCost P (word p U) U j c ≤
      irregularCost A k (lengthOf j) * (4:ℝ)^d * (1+cycleScale n j)^2 := by
  have hu := arbitrary_second hP hn hA hk (j := lengthOf j) (a := word p U)
    (by rwa [word_size]) (fun q h => coded_local hd ((word_fits_iff ..).mp h))
    (word_domain p U) ha hz c
  refine hu.trans (irregular_rate (B := 1) (C := level A k (lengthOf j))
    (by positivity) (by unfold cycleScale; positivity) (by unfold level intensity; positivity)
    (script_price hA (by omega : U.card ≤ k)) ?_)
  have hh : 0 ≤ cycleScale n j := by unfold cycleScale; positivity
  nlinarith

theorem regular_many (hd : coded p U 1) (hl : cycleScale n j ≤ n) :
    refreshed P (word p U) (fun q => ((several U (lengthOf j) 2 q).card:ℝ)^2) ≤
      manyCost A k (lengthOf j)*cycleScale n j := by
  have hu := many_second hP hn hA hk (j := lengthOf j) (a := word p U)
    (by rwa [word_size]) (fun q h => coded_local hd ((word_fits_iff ..).mp h))
    (word_domain p U) ha hz 2
  refine hu.trans (many_rate (B := intensity A k (lengthOf j)) (C := level A k (lengthOf j))
    (by positivity) (by linarith) (by unfold cycleScale; positivity)
    (by unfold level intensity; positivity) (script_price hA (by omega : U.card ≤ k)) ?_)
  refine (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (lengthOf j:ℝ)*(A*k/n))).trans_eq ?_
  unfold intensity
  field_simp

end Window
end Virial.RandomMatching.Connected
