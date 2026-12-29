import Virial.RandomLiftCanonical

/-! The pairwise precision condition in terms of adjacency characteristic
polynomials, with common admissible sizes. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation Bass

variable {r : ℕ} {F G : Base r}

theorem label_zero (F : Base r) (u : ℝ) (hu : ¬∃ x : ℝ, x^2 = u ∧ |x| ≠ (r:ℝ)) :
    (modes F.graph F.regular).label u = 0 := by
  refine sum_eq_zero fun i hi => ?_
  exact if_neg (fun hh => hu ⟨_,hh,(mem_filter.mp hi).2⟩)

theorem label_iff (hd : 3 ≤ r) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    (F.profile hd ha hb).adj = (G.profile hd ha hb).adj ↔ F.characteristic = G.characteristic := by
  refine ⟨Base.characteristic_eq hd ha hb,?_⟩
  intro he
  funext u
  change (modes F.graph F.regular).label u = (modes G.graph G.regular).label u
  by_cases h : ∃ x : ℝ, x^2 = u ∧ |x| ≠ (r:ℝ)
  · obtain ⟨x,rfl,hx⟩ := h
    rw [count_inside _ F.regular F.bipartite hx,count_inside _ G.regular G.bipartite hx,
      ← root_count (hermitian F.graph),← root_count (hermitian G.graph)]
    unfold Base.characteristic at he
    rw [he]
  · rw [label_zero F _ h,label_zero G _ h]

variable {l : Filter ℕ} {k : ℕ → ℕ} {P Q : (n : ℕ) → Law (Pairing n r)}

theorem precision_upper (hd : 3 ≤ r) (hl : l ≤ atTop) (H : ℕ → Base r) (h : ℕ)
    (hg : Tendsto k l atTop) (hk : Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0))
    (hp : ∀ᶠ n in l, IsLift (H h) (P n)) (B : ℕ → ℕ)
    (hpair : ∀ i, (H i).characteristic ≠ (H h).characteristic → ∀ t : ℕ,
      ∀ᶠ n in l, admissible (H i) n → (t:ℝ) ≤ precisionRatio n (k n) (B n))
    (z : (n : ℕ) → Pairing n r → ℝ)
    (hz : ∀ᶠ n in l, ∀ p, |z n p - observation p (k n)| ≤
      1 / (2:ℝ)^(B n) * observation p (k n)) :
    Tendsto (fun n => error (fun i => (H i).characteristic) (fun i => model hd (H i))
      (candidateList (fun i => admissible (H i) n) (budget k B n)) h (P n) (k n)
      (limited n r (k n) (budget k B n)) (z n)) l (𝓝 0) := by
  let R := fun i => (H i).profile hd (show (0:ℝ) ≤ 1 by norm_num) le_rfl
  have hv : ∀ᶠ n in l, admissible (H h) n := by
    filter_upwards [hp] with n hp'
    obtain ⟨N,D,u,v,_,⟨C⟩⟩ := hp'
    exact ⟨N,by simpa [Row,two_mul] using Fintype.card_congr C.chart⟩
  have hu := cover_recovery_bits hd hl R h hg hk (lift_cover hl hd hp)
    (fun n i => admissible (H i) n) B hv
    (fun i hi => hpair i (mt (label_iff hd zero_le_one le_rfl).mpr hi)) z hz
  refine squeeze_zero' (Eventually.of_forall fun _ => event_nonneg _ _) ?_ hu
  refine Eventually.of_forall fun n => eventMass_mono _ ?_
  intro p hne he
  let m := limited n r (k n) (budget k B n)
  let j := selectIndex (fun i => productLaw (model hd (H i)) m)
    (candidateList (fun i => admissible (H i) n) (budget k B n))
    (readCount n r (k n) m (z n p))
  exact hne (Base.characteristic_eq (F := H j) (H := H h) hd zero_le_one le_rfl he)

end Virial.RandomMatching.Inverse.Lift
