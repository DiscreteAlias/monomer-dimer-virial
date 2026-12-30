import Virial.RandomNoiseCondition
import Virial.RandomConnectedPorts
import Virial.RandomConnectedComparison

/-!
# Transfer any marked vector by conditioning on the zero double-edge coordinate
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window


variable {X Y : Type} {P : Law X} {Q : Law Y} {δ : ℝ}

theorem split_event (P : Law X) (A B : Set X) :
    eventMass P (A ∩ B) + eventMass P (A ∩ Bᶜ) = eventMass P A := by
  have hh := (eventMass_hasSum P (A ∩ B)).add (eventMass_hasSum P (A ∩ Bᶜ))
  have he : (fun x => (A ∩ B).indicator P.mass x + (A ∩ Bᶜ).indicator P.mass x) = A.indicator P.mass := by
    ext x
    by_cases h : x ∈ B <;> simp [Set.indicator,h]
  rw [he] at hh
  exact hh.unique (eventMass_hasSum P A)

theorem ratio_one {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q) (hb : 0 ≤ b) (hbq : b ≤ q)
    (he : |a-b| ≤ δ) (hf : |p-a-(q-b)| ≤ δ) :
    |a/p-b/q| * p ≤ δ := by
  have hw : 0 ≤ b/q := div_nonneg hb hq.le
  have hv : 0 ≤ 1-b/q := sub_nonneg.mpr ((div_le_one hq).mpr hbq)
  have hh := add_le_add (mul_le_mul_of_nonneg_left he hv) (mul_le_mul_of_nonneg_left hf hw)
  rw [show |a/p-b/q| * p = |(a/p-b/q)*p| by rw [abs_mul,abs_of_pos hp]]
  have hid : (a/p-b/q)*p = (1-b/q)*(a-b) - (b/q)*(p-a-(q-b)) := by
    field_simp
    ring
  rw [hid]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hv,abs_of_nonneg hw]
  linarith

theorem joint_ratio {A B : Set X} {C D : Set Y}
    (hp : 0 < eventMass P A) (hq : 0 < eventMass Q C)
    (he : |eventMass P (A ∩ B) - eventMass Q (C ∩ D)| ≤ δ)
    (hf : |eventMass P (A ∩ Bᶜ) - eventMass Q (C ∩ Dᶜ)| ≤ δ) :
    |eventMass P (A ∩ B)/eventMass P A - eventMass Q (C ∩ D)/eventMass Q C| ≤
      δ / max (eventMass P A) (eventMass Q C) := by
  have ht : |eventMass P A - eventMass P (A ∩ B) -
      (eventMass Q C - eventMass Q (C ∩ D))| ≤ δ := by
    rw [show eventMass P A - eventMass P (A ∩ B) = eventMass P (A ∩ Bᶜ) by
      linarith only [split_event P A B],show eventMass Q C - eventMass Q (C ∩ D) =
      eventMass Q (C ∩ Dᶜ) by linarith only [split_event Q C D]]
    exact hf
  rcases le_total (eventMass Q C) (eventMass P A) with h|h
  · rw [max_eq_left h,le_div_iff₀ hp]
    exact ratio_one hp hq (event_nonneg _ _) (eventMass_mono Q Set.inter_subset_left) he ht
  rw [max_eq_right h,le_div_iff₀ hq,abs_sub_comm]
  exact ratio_one hq hp (event_nonneg _ _) (eventMass_mono P Set.inter_subset_left)
    (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])

variable {n r : ℕ}

def observed (f : Pairing n r → X) (p : Pairing n r) := ((circuits p 2).card,f p)

theorem simple_transfer {P : Law (Pairing n r)} {Q : Law (ℕ × X)} {f : Pairing n r → X}
    (h : NearLaw P (observed f) Q δ)
    (hp : 0 < eventMass P (Noise.simples n r))
    (hq : 0 < eventMass Q {z | z.1 = 0}) (E : Set X) :
    |eventMass (Noise.condition P (Noise.simples n r) hp) (f ⁻¹' E) -
      eventMass Q ({z | z.1 = 0} ∩ (Prod.snd ⁻¹' E))/eventMass Q {z | z.1 = 0}| ≤
      δ / max (eventMass P (Noise.simples n r)) (eventMass Q {z | z.1 = 0}) := by
  rw [Noise.condition_event]
  have hx (F : Set X) : |eventMass P (Noise.simples n r ∩ (f ⁻¹' F)) -
      eventMass Q ({z | z.1 = 0} ∩ (Prod.snd ⁻¹' F))| ≤ δ := by
    have he : observed f ⁻¹' ({z | z.1 = 0} ∩ (Prod.snd ⁻¹' F)) =
        Noise.simples n r ∩ (f ⁻¹' F) := by
      ext p
      simp [observed,Noise.simples,Inventory.simple_iff_two]
    rw [← he]
    exact h _
  exact joint_ratio hp hq (hx E) (hx Eᶜ)

end Window
end Virial.RandomMatching.Connected
