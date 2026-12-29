import Virial.RandomNoiseKernel

/-! Condition the joint approximation only after integrating over markings.
Coordinate zero counts unordered pairs of parallel edges. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r m : ℕ} {P : Law (Pairing n r)} {μ : Means} {mu2 δ : ℝ}

def withPairs (μ : Means) (mu2 : ℝ) (h : 0 ≤ mu2) : Means where
  rate i := if i = 0 then mu2 else μ.rate i
  nonneg i := by split; exact h; exact μ.nonneg i

def emptyPairs (hm : 0 < m) : Set (Fin m → ℕ) := {z | z ⟨0,hm⟩ = 0}
def simples (n r : ℕ) := {p : Pairing n r | SimplePair p}

theorem zero_product (hm : 0 < m) (hz : μ.rate 0 = 0) (hl : 0 ≤ mu2) (z : Fin m → ℕ) :
    (emptyPairs hm).indicator (productLaw (withPairs μ mu2 hl) m).mass z =
    Real.exp (-mu2) * (productLaw μ m).mass z := by
  let i : Fin m := ⟨0,hm⟩
  let f := fun j : Fin m => Stein.Smoothing.mass ((withPairs μ mu2 hl).rate j) (z j)
  let g := fun j : Fin m => Stein.Smoothing.mass (μ.rate j) (z j)
  have h : (∏ j ∈ univ.erase i, f j) = ∏ j ∈ univ.erase i, g j := by
    refine prod_congr rfl fun j hj => ?_
    have ne : j.val ≠ 0 := fun hv => (mem_erase.mp hj).1 (Fin.ext hv)
    simp only [f,g,withPairs,if_neg ne]
  rw [Set.indicator_apply]
  change (if z ∈ emptyPairs hm then ∏ j, f j else 0) = Real.exp (-mu2) * ∏ j, g j
  rw [← mul_prod_erase univ f (mem_univ i),← mul_prod_erase univ g (mem_univ i),h]
  have hi : i.val = 0 := rfl
  by_cases he : z i = 0
  · rw [if_pos (show z ∈ emptyPairs hm from he)]
    simp [he,f,g,hi,hz,withPairs,Stein.Smoothing.mass]
  · have hg : g i = 0 := by simp [g,hi,hz,Stein.Smoothing.mass,zero_pow he]
    rw [if_neg (show z ∉ emptyPairs hm from he),hg,zero_mul,mul_zero]

theorem zero_event (hm : 0 < m) (hz : μ.rate 0 = 0) (hl : 0 ≤ mu2) (E : Set (Fin m → ℕ)) :
    eventMass (productLaw (withPairs μ mu2 hl) m) (emptyPairs hm ∩ E) =
      Real.exp (-mu2) * eventMass (productLaw μ m) E := by
  rw [eventMass,eventMass,← tsum_mul_left]
  apply tsum_congr
  intro z
  by_cases he : z ∈ E
  · rw [Set.indicator_of_mem he]
    have hx : (emptyPairs hm ∩ E).indicator (productLaw (withPairs μ mu2 hl) m).mass z =
        (emptyPairs hm).indicator (productLaw (withPairs μ mu2 hl) m).mass z := by
      simp [Set.indicator,he]
    exact hx.trans (zero_product hm hz hl z)
  · simp [Set.indicator,he]

theorem joint (hm : 0 < m) (hz : μ.rate 0 = 0) (hl : 0 ≤ mu2)
    (ha : NearLaw P (fun p => counts p m) (productLaw (withPairs μ mu2 hl) m) δ)
    (E : Set (Fin m → ℕ)) :
    |eventMass P (simples n r ∩ ((fun p => inventory p m) ⁻¹' E)) -
       Real.exp (-mu2) * eventMass (productLaw μ m) E| ≤ δ := by
  have h := ha (emptyPairs hm ∩ E)
  rw [zero_event hm hz hl] at h
  have eq : ((fun p : Pairing n r => counts p m) ⁻¹' (emptyPairs hm ∩ E)) =
      simples n r ∩ ((fun p => inventory p m) ⁻¹' E) := by
    ext p
    have h₁ : counts p m ∈ emptyPairs hm ↔ SimplePair p :=
      (Inventory.simple_iff_two p).symm
    simp only [Set.mem_preimage,Set.mem_inter_iff,h₁,simples,Set.mem_setOf_eq]
    by_cases hp : SimplePair p
    · simp only [counts_eq hp]
    · simp [hp]
  rwa [eq] at h

theorem survival (hm : 0 < m) (hz : μ.rate 0 = 0) (hl : 0 ≤ mu2)
    (ha : NearLaw P (fun p => counts p m) (productLaw (withPairs μ mu2 hl) m) δ) :
    |eventMass P (simples n r) - Real.exp (-mu2)| ≤ δ := by
  have h := joint hm hz hl ha Set.univ
  have hu : eventMass (productLaw μ m) Set.univ = 1 := by
    simpa only [eventMass,Set.indicator_univ] using (productLaw μ m).total.tsum_eq
  simpa only [Set.preimage_univ,Set.inter_univ,hu,mul_one] using h

theorem conditioned (hm : 0 < m) (hz : μ.rate 0 = 0) (hl : 0 ≤ mu2)
    (ha : NearLaw P (fun p => counts p m) (productLaw (withPairs μ mu2 hl) m) δ)
    (hp : 0 < eventMass P (simples n r)) :
    NearLaw (condition P _ hp) (fun p => inventory p m) (productLaw μ m)
      (2*δ / eventMass P (simples n r)) := by
  intro E
  rw [condition_event,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_div_iff_of_pos_right hp]
  have h := joint hm hz hl ha E
  have hs := survival hm hz hl ha
  have he := prob_le (productLaw μ m) E
  have h₀ := event_nonneg (productLaw μ m) E
  have hd := (abs_nonneg _).trans hs
  have hb := mul_le_mul hs he h₀ hd
  rw [← abs_of_nonneg h₀,← abs_mul] at hb
  rw [mul_one] at hb
  rw [abs_le] at hb h ⊢
  constructor <;> linarith

end Virial.RandomMatching.Inverse.Noise
