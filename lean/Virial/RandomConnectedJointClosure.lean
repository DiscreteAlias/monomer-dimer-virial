import Virial.RandomConnectedDyadic
import Virial.RandomConnectedJointSimple

/-!
# Assemble smoothing, short-time and shell errors for arbitrary joint events before conditioning
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window


variable {X Y : Type} {P : Law X} {Q : Law Y} {A E H S M : ℝ} {N : ℕ}

structure Comparison (P : Law X) (f : X → Y) (Q : Law Y) (N : ℕ)
    (A E H S M : ℝ) : Prop where
  nonneg : 0 ≤ A ∧ 0 ≤ E ∧ 0 ≤ M
  shells : ∃ d : ℕ → ℝ, (∀ j, 0 ≤ d j) ∧
    (∀ j ≤ N, d j ≤ E + A * (2 + ∑ i ∈ range (j+1), shell d i)) ∧
    ∀ T : Set Y, ∃ x y z : ℝ,
      |eventMass P (f ⁻¹' T) - x| + |eventMass Q T - y| ≤ S ∧
      |x-z| ≤ H ∧ |z-y| ≤ M*d N

def comparisonCost (N : ℕ) (A E H S M : ℝ) := S + H + M*((E+6*A)*Real.exp (A*N))

theorem joint_close {f : X → Y} (h : Comparison P f Q N A E H S M) :
    NearLaw P f Q (comparisonCost N A E H S M) := by
  intro T
  obtain ⟨hA,hE,hM⟩ := h.nonneg
  obtain ⟨d,hd,hh,hf⟩ := h.shells
  obtain ⟨x,y,z,hs,hx,hz⟩ := hf T
  have he := hz.trans (mul_le_mul_of_nonneg_left (delayed hA hE hd hh) hM)
  have ht (a b x y z : ℝ) :
      |a-b| ≤ |a-x|+|b-y|+|x-z|+|z-y| := by
    have h1 := abs_sub_le a x b
    have h2 := abs_sub_le x z b
    have h3 := abs_sub_le z y b
    rw [abs_sub_comm y b] at h3
    linarith
  exact (ht _ _ x y z).trans (add_le_add (add_le_add hs hx) he)

theorem joint_simple {n r : ℕ} {P : Law (Pairing n r)} {Q : Law (ℕ × X)}
    {f : Pairing n r → X} (h : Comparison P (observed f) Q N A E H S M)
    (hp : 0 < eventMass P (Noise.simples n r))
    (hq : 0 < eventMass Q {z | z.1 = 0}) (T : Set X) :
    |eventMass (Noise.condition P (Noise.simples n r) hp) (f ⁻¹' T) -
      eventMass Q ({z | z.1 = 0} ∩ (Prod.snd ⁻¹' T))/eventMass Q {z | z.1 = 0}| ≤
      comparisonCost N A E H S M / max (eventMass P (Noise.simples n r))
        (eventMass Q {z | z.1 = 0}) :=
  simple_transfer (joint_close h) hp hq T

end Window
end Virial.RandomMatching.Connected
