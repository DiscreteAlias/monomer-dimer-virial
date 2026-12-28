import Virial.RandomLiftEstimate
import Virial.RandomBassRecovery

/-! Growing windows for typed permutations. The finite-mean version
requires no trace hypothesis. For the base-specific version only
the sum of first-moment errors remains to be controlled. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation

variable {n r m : ℕ} {A C : ℝ} {P : Law (Pairing n r)}

def envelope (r : ℕ) (A : ℝ) := 2 + A + base r A + 2^12

theorem window_budget (hA : 0 ≤ A) (he : C = envelope r A)
    (hn : C^42 ≤ (n:ℝ)) (hm : 2*(m:ℝ) ≤ 1/(42*Real.log C) * Real.log n) :
    Budget n r m A (C^(4*m+1)) ∧ 28 * (C^(4*m+1))^7 / n ≤ 28 / Real.sqrt n := by
  have hb := one_base r hA
  unfold envelope at he
  have hc : 2 ≤ C := by linarith
  have h₁ : 1 ≤ C := by linarith
  have hp : 0 < C := by linarith
  have hl := Real.log_pos (by linarith : 1 < C)
  have hn' : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn
  have ht := Real.log_le_log (by positivity) hn
  rw [Real.log_pow] at ht
  push_cast at ht
  have hw : 42 * Real.log C * (2*(m:ℝ)) ≤ Real.log n := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at hm
    linarith
  let U := C^(4*m+1)
  have hu : U^14 ≤ (n:ℝ) := by
    unfold U
    rw [← Real.log_le_log_iff (by positivity) hn',Real.log_pow,Real.log_pow]
    push_cast
    linarith
  have hlo : C ≤ U := (pow_one C).symm.trans_le (pow_le_pow_right₀ h₁ (by omega))
  have hu' : 1 ≤ U := h₁.trans hlo
  refine ⟨⟨hc.trans hlo, (show A ≤ C by linarith).trans hlo,?_,?_,?_,
    (pow_le_pow_right₀ hu' (by decide : 8 ≤ 14)).trans hu⟩,?_⟩
  · have hh : ((4*m:ℕ):ℝ)+1 ≤ (2:ℝ)^(4*m+1) := by
      exact_mod_cast (show 4*m+1 < 2^(4*m+1) from Nat.lt_two_pow_self).le
    exact hh.trans (pow_le_pow_left₀ (by norm_num) hc _)
  · exact (pow_le_pow_left₀ (by linarith) (show base r A ≤ C by linarith) _).trans
      (pow_le_pow_right₀ h₁ (by omega))
  · rw [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) (show (2:ℝ)^12 ≤ C by linarith) _).trans
      (pow_le_pow_right₀ h₁ (by omega))
  · have hsq : U^7 ≤ Real.sqrt n := by
      apply Real.le_sqrt_of_sq_le
      rw [← pow_mul]
      exact hu
    rw [div_le_div_iff₀ hn' (Real.sqrt_pos.mpr hn')]
    have hh := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (n:ℝ))
    rw [Real.mul_self_sqrt hn'.le] at hh
    change 28 * U^7 * _ ≤ _
    linarith

def radius (r : ℕ) (A : ℝ) := 1 / (42 * Real.log (envelope r A))
def slack (n : ℕ) : ℝ := 28 / Real.sqrt n

theorem radius_pos (r : ℕ) (hA : 0 ≤ A) : 0 < radius r A := by
  have h := one_base r hA
  have hh := Real.log_pos (show 1 < envelope r A by unfold envelope; linarith)
  unfold radius
  positivity

theorem cast_top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun x => ?_
  obtain ⟨k,hk⟩ := exists_nat_gt x
  exact (eventually_ge_atTop k).mono fun n hn => hk.le.trans (Nat.cast_le.mpr hn)

theorem slack_zero : Tendsto slack atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp cast_top)


theorem growing_approximation (hA : 0 ≤ A) (hP : Blocks P A) (hs : simple P)
    (hn : envelope r A ^ 42 ≤ (n:ℝ)) (hm : 2*(m:ℝ) ≤ radius r A * Real.log n) :
    eventMass P {p | ¬ CleanSimple p m} ≤ slack n ∧
    NearLaw P (fun p => inventory p m) (productLaw (exactRates P) m) (slack n) := by
  obtain ⟨b,hb⟩ := window_budget hA rfl hn hm
  obtain ⟨hc,hq⟩ := finite_clean_poisson b hA hP hs (exactRates P)
  have hz : drift P (exactRates P) m = 0 := by simp [drift,exact_rate hP]
  rw [hz,mul_zero,zero_add] at hq
  exact ⟨hc.trans hb, fun E => (hq E).trans hb⟩

variable {l : Filter ℕ} {law : (n : ℕ) → Law (Pairing n r)}

theorem window (hl : l ≤ atTop) (hA : 0 ≤ A)
    (hp : ∀ᶠ n in l, Blocks (law n) A ∧ simple (law n)) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℕ → ℝ, Tendsto δ l (𝓝 0) ∧
    ∀ᶠ (n : ℕ) in l, ∀ m : ℕ, 2*(m:ℝ) ≤ c * Real.log n →
      eventMass (law n) {p | ¬ CleanSimple p m} ≤ δ n ∧
      NearLaw (law n) (fun p => inventory p m) (productLaw (exactRates (law n)) m) (δ n) := by
  refine ⟨_,radius_pos r hA,_,slack_zero.mono_left hl,?_⟩
  have hn : ∀ᶠ n : ℕ in l, envelope r A ^ 42 ≤ (n:ℝ) :=
    (cast_top.mono_left hl).eventually (eventually_ge_atTop _)
  filter_upwards [hp,hn] with n hp' hn'
  exact fun _ hm => growing_approximation hA hp'.1 hp'.2 hn' hm

end Virial.RandomMatching.Inverse.Lift
