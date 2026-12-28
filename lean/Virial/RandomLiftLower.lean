import Virial.RandomLiftRealize
import Virial.RandomSingleLower

/-! The common rounding obstruction needs no cycle-law premise for lifts. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation Bass

variable {r : ℕ} {F G : Base r}
variable {l : Filter ℕ} {k : ℕ → ℕ} {P Q : (n : ℕ) → Law (Pairing n r)}

theorem short_absence {μ : Means} (hl : l ≤ atTop) (h : CoverInput P μ l) (T : ℕ) :
    ZeroInput P T l := by
  obtain ⟨c,hc,δ,hδ,hp⟩ := h.cycles
  have hn : ∀ᶠ n : ℕ in l, 2*(T:ℝ)/c ≤ Real.log n :=
    ((Real.tendsto_log_atTop.comp cast_top).mono_left hl).eventually (eventually_ge_atTop _)
  have ht := (hp.and hn).mono (fun n h => h.1 T
    (by rw [mul_comm c]; exact (div_le_iff₀ hc).mp h.2))
  refine ⟨squeeze_zero' (Eventually.of_forall fun _ => event_nonneg _ _) ?_ hδ,
    μ,δ,hδ,ht.mono fun _ h => h.2⟩
  filter_upwards [ht] with n h
  refine le_trans (eventMass_mono _ ?_) h.1
  intro p hp hh
  exact hp ⟨hh.1,fun j hj => hh.2 j (by omega)⟩

theorem precision_lower [l.NeBot] (hd : 3 ≤ r) (hl : l ≤ atTop)
    (hne : F.characteristic ≠ G.characteristic)
    (hg : Tendsto k l atTop) (hk : Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0))
    (hp : ∀ᶠ n in l, IsLift F (P n)) (hq : ∀ᶠ n in l, IsLift G (Q n))
    (B : ℕ → ℕ) (T : ℕ) (hb : ∀ᶠ n in l, precisionRatio n (k n) (B n) ≤ (T:ℝ))
    (test : ℕ → ℝ → Polynomial ℝ) :
    ¬(Tendsto (fun n => eventMass (P n) {p | test n (report n r (k n) (1/(2:ℝ)^(B n)) p)
        ≠ F.characteristic}) l (𝓝 0) ∧
      Tendsto (fun n => eventMass (Q n) {p | test n (report n r (k n) (1/(2:ℝ)^(B n)) p)
        ≠ G.characteristic}) l (𝓝 0)) := by
  have hc := lift_cover hl hd hp
  have hd' := lift_cover hl hd hq
  obtain ⟨S,hS,hs⟩ := (hc.local_input hl hk).tight hd hl hk
  obtain ⟨U,hU,hu⟩ := (hd'.local_input hl hk).tight hd hl hk
  refine precision_impossible hne hd hl hS hU hk hs hu (short_absence hl hc T)
    (short_absence hl hd' T) ?_ test
  filter_upwards [hb,tendsto_atTop.1 hg 1,(eventually_ge_atTop 1).filter_mono hl,
    hk.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n h ht hn hh
  have he : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  change ((k n:ℝ)/n) < 1 at hh
  rw [div_lt_iff₀ he,one_mul] at hh
  exact ⟨(bits_lower ht (by exact_mod_cast hh) (B n) T).mpr h,
    div_le_self (by norm_num) (one_le_pow₀ (by norm_num))⟩

end Virial.RandomMatching.Inverse.Lift
