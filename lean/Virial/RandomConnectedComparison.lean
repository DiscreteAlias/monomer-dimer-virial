import Virial.RandomConnectedCertificate
import Virial.RandomConnectedGenerator

/-!
# A cycle coordinate in the joint comparison on a fixed block mask

The covariance term stays signed and the auxiliary mark is arbitrary.
The bound keeps the mark change and centered drift visible. The third
term comes from a deterministic test on legal one- and two-cycle unions.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}

def cycleScale (n : ℕ) (j : Fin m) := (2:ℝ)^(lengthOf j)/n

theorem window_comparison {d k h : ℕ} {u v : Stub n r → Fin d} {w B C : ℝ}
    (i : Fin m) (f : Pairing n r → (Fin m → ℕ) → ℝ) (L c : Fin m → ℝ)
    (hA : 0 ≤ A) (hn : 0 < n) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hw : ∀ p, P.mass p = if ∀ x, v (p x) = u x then w else 0)
    (hv : Noise.large v A) (ha : A*k ≤ (n:ℝ)) (hf : k*(A/n*k) ≤ (1:ℝ)/2)
    (hsmall : 30 * k * hitRate n r k A ≤ 1)
    (hi : h < lengthOf i) (hk : lengthOf i ≤ k)
    (hc : ∀ j, 0 ≤ c j)
    (hl : ∀ j p, |slope f j p| ≤ L j)
    (h2 : ∀ p z j l, |diff (diff (f p) j) l z| ≤ B * c j * c l)
    (hx : ∀ j, c j ≠ 0 → h < lengthOf j ∧
      2*lengthOf i + (lengthOf j + lengthOf j) ≤ k ∧
      (2:ℝ)^(lengthOf j) ≤ n * ((2:ℝ)^h)^2 ∧ (2:ℝ)^(lengthOf j) ≤ (n:ℝ)^2)
    (he : ∀ (q : Pairing n r) (s : EdgeSet n r), s ∈ circuits q (lengthOf i) →
      0 < prob P (word q s) → ∀ j, c j ≠ 0 →
      Residual.Priced u v q s i j (cycleScale n j) C (k*(A/n*k))) :
    |generator P i f - ∑ j, excess P i j * expectation P (slope f j)| ≤
      ((∑ a ∈ words n r i, prob P a * expectation P (markCost i a f)) +
        Lift.mean P i * (B * ((m:ℝ) * ∑ j, (c j)^2 *
          jumpBudget r k A C i (cycleScale n j)))) +
      ∑ j, L j * expectation P (fun p => |signedDrift P i j p - excess P i j|) := by
  have hP : Blocks P A := ⟨d,u,v,w,hv,hw⟩
  apply generator_comparison hP i f L hl
  apply averaged_remainder hP hn hA ha hk hsmall hC f c (cycleScale n) hc hB h2
  · intro j hj
    obtain ⟨hj',_,hcap,hu⟩ := hx j hj
    have hpos : 0 < (n:ℝ) := by positivity
    unfold cycleScale
    refine ⟨?_,?_,by positivity,length_budget hn hi hj' hcap⟩
    · rw [mul_div_cancel₀ _ hpos.ne']
      exact one_le_pow₀ (by norm_num)
    · rw [div_le_iff₀ hpos,← sq]
      exact hu
  · intro q s hs hp j hj
    have hk' := (hx j hj).2.1
    rw [← (mem_circuits.mp hs).1] at hk'
    exact Residual.enumerated_of_priced hA hn hw hv hk' ha hf hp
      (by unfold cycleScale; positivity) (he q s hs hp j hj)

end Virial.RandomMatching.Connected
