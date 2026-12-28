import Virial.RandomScalarFixed
import Virial.RandomCircuitDiscrepancy
import Virial.RandomSimpleCyclesConnected

/-!
# Independent Poisson approximation at every fixed cutoff

The event error tends to zero uniformly over all events of the count
vector. This applies to the pairing model, the conditional simple pairing
and the uniform graph on two given labelled parts.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inventory
open Stein

variable {m n r : ℕ}

theorem fixed_raw_counts (hr : 3 ≤ r) (m : ℕ) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, RawBound n r m (ε n) :=
  Scalar.fixed_raw_of_averaged hr (averaged_circuit_limit hr)

theorem fixed_counts (hr : 3 ≤ r) (hm : 2 ≤ m) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, CountBound n r m (ε n) :=
  Scalar.fixed_counts_of_averaged hr hm (averaged_circuit_limit hr)

def poissonEvent (r : ℕ) (P : Vector m → Prop) : ℝ :=
  ∑' z, if P z then poisson r m z else 0

theorem poissonEvent_bounds (hr : 3 ≤ r) (P : Vector m → Prop) :
    0 ≤ poissonEvent r P ∧ poissonEvent r P ≤ 1 := by
  have h₀ (z : Vector m) : (0:ℝ) ≤ if P z then poisson r m z else 0 := by
    split
    · exact poisson_nonneg hr z
    · exact le_rfl
  have h (z : Vector m) : (if P z then poisson r m z else 0) ≤ poisson r m z := by
    split
    · exact le_rfl
    · exact poisson_nonneg hr z
  exact ⟨tsum_nonneg h₀, ((Summable.of_nonneg_of_le h₀ h
    (poisson_total hr m).summable).tsum_le_tsum h (poisson_total hr m).summable).trans_eq
      (poisson_total hr m).tsum_eq⟩

theorem simple_event_bound (hr : 3 ≤ r) (hm : 2 ≤ m) (hrn : r ≤ n)
    {ε : ℝ} (ht : RawBound n r m ε) (P : Vector m → Prop) :
    |simpleProb n r (fun p => P (observed m p)) - poissonEvent r P| ≤
      2 * ε / pairingFraction n r SimplePair := by
  have hd := simplicity_pos hrn
  have h₀ := zero_event hm ht (fun _ => True)
  simp only [and_true,if_true,(poisson_total hr m).tsum_eq,mul_one] at h₀
  have h := zero_event hm ht P
  have hε := (abs_nonneg _).trans h₀
  obtain ⟨ha,hb⟩ := poissonEvent_bounds hr P
  have hd' := mul_le_mul_of_nonneg_right h₀ ha
  have he := hd'.trans (mul_le_of_le_one_right hε hb)
  rw [simpleProb,div_sub' _ _ _ hd.ne',abs_div,abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  have h₁ := abs_le.mp h
  have h₂ := abs_le.mp (show |(pairingFraction n r SimplePair - zeroMass r) *
    poissonEvent r P| ≤ ε by rw [abs_mul, abs_of_nonneg ha]; exact he)
  unfold poissonEvent at h₂ ⊢
  apply abs_le.mpr
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem fixed_event_bound (hr : 3 ≤ r) (hm : 2 ≤ m) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Vector m → Prop,
      |simpleProb n r (fun p => P (observed m p)) - poissonEvent r P| < δ := by
  obtain ⟨ε,he,ht⟩ := fixed_raw_counts hr m
  obtain ⟨a,ha,hs⟩ := simplicity_floor (by omega : 0 < r)
  have hu : Tendsto (fun n => 2 * ε n / a) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using (he.const_mul 2).div_const a
  filter_upwards [eventually_ge_atTop r,hs,hu.eventually (gt_mem_nhds hd)] with n hn h₁ h₂
  intro P
  have hε := (abs_nonneg _).trans (ht n (fun _ => True))
  exact (simple_event_bound hr hm hn (ht n) P).trans_lt
    ((div_le_div_of_nonneg_left (by positivity) ha h₁).trans_lt h₂)

theorem fixed_graph_events (hr : 3 ≤ r) (hm : 2 ≤ m) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Vector m → Prop,
      |fraction n r (fun A => P (graphObserved m A)) - poissonEvent r P| < δ := by
  filter_upwards [eventually_ge_atTop r,fixed_event_bound hr hm hd] with n hn h
  intro P
  rw [graphObserved_event hn P]
  exact h P

end Virial.RandomMatching.Inventory
