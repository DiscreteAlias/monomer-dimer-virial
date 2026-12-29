import Virial.RandomNoiseTail

/-! The decoded prefix itself has the product approximation uniformly
over all events. In particular the event may depend on the sample size. -/
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift Bass

variable {n r k m : ℕ} {S δ : ℝ} {μ : Means}

theorem decoded_near (P : Law (Pairing n r)) (hd : 3 ≤ r) (hk : k ≤ n) (hm : 2*m ≤ k)
    (hg : 0 < gap n r k) (hS : 1 ≤ S) (hs : S*scale n r k ≤ 1)
    (ha : NearLaw P (fun p => inventory p m) (productLaw μ m) δ) :
    NearLaw P (fun p => readCount n r k m (observation p k)) (productLaw μ m)
      (δ + eventMass P {p | ¬ Good p k m S (observation p k)}) := by
  intro E
  let d := fun p : Pairing n r => readCount n r k m (observation p k)
  let f := fun p : Pairing n r => inventory p m
  let B := {p : Pairing n r | ¬ Good p k m S (observation p k)}
  have hl : eventMass P (f ⁻¹' E) ≤ eventMass P (d ⁻¹' E) + eventMass P B := by
    refine error_union P ?_
    intro p hp
    by_cases h : Good p k m S (observation p k)
    · left
      change readCount n r k m (observation p k) ∈ E
      rw [readCount_eq hd hk h.1 h.2.1 hm hg hS hs h.2.2]
      exact hp
    · exact Or.inr h
  have hu : eventMass P (d ⁻¹' E) ≤ eventMass (productLaw μ m) E + δ + eventMass P B :=
    decision_transfer P E hd hk hm hg hS hs ha
  have ht : -δ ≤ eventMass P (f ⁻¹' E) - eventMass (productLaw μ m) E := (abs_le.mp (ha E)).1
  change |eventMass P (d ⁻¹' E) - eventMass (productLaw μ m) E| ≤ δ + eventMass P B
  rw [abs_le]
  constructor <;> linarith

/-- Decoding at any growing sublinear order for a fixed positive retention.
No class labels or smaller matching counts are supplied to readCount. -/
theorem decoded_sublinear {F : Base r} {a : ℝ} {l : Filter ℕ} {j : ℕ → ℕ}
    (hd : 3 ≤ r) (hl : l ≤ atTop) (ha : 0 < a) (hu : a ≤ 1)
    (hF : ∀ᶠ n in l, admissible F n)
    (hj : Tendsto j l atTop) (hk : Tendsto (fun n => (j n:ℝ)/n) l (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε l (𝓝 0) ∧ ∀ᶠ n in l,
      NearLaw (experiment F hd ha.le n)
        (fun p => readCount n r (j n) (depth n r (j n)) (observation p (j n)))
        (productLaw (F.profile hd ha.le hu).means (depth n r (j n))) (ε n) := by
  obtain ⟨S,η,hS,hη,hbad,hnear⟩ := depth_inputs hd hl ha hu hF hj hk
  have h := hη.add hbad
  rw [zero_add] at h
  refine ⟨_,h,?_⟩
  have hs := ((scale_zero hd hl hk).const_mul S).eventually (gt_mem_nhds (show S*0 < 1 by simp))
  filter_upwards [sublinear_range hd hl hk,hs,hnear] with n hn hx hy
  exact decoded_near _ hd hn.1 (depth_le _ _ _) hn.2.1 hS (le_of_lt hx) hy

end Virial.RandomMatching.Inverse.Noise
