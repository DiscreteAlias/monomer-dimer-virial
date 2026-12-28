import Virial.RandomSingleSymmetry
import Virial.RandomSinglePrecision
import Virial.RandomSingleBits

/-!
# Uniform bijections within fixed types

In a noiseless lift, the types are the edges of the hidden base. Each
type has N copies on each side. Its uniform matching is independent of
the others. Equivalently the pairing is uniform on all type-preserving
bijections. The decoder never sees the types.
-/
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse
open Estimation

variable {n r : ℕ} {A : ℝ} {P : Law (Pairing n r)}

def Blocks (P : Law (Pairing n r)) (A : ℝ) :=
  ∃ (D : ℕ) (u v : Stub n r → Fin D) (w : ℝ),
    (∀ y, 2*(n:ℝ) ≤ A * ((univ.filter fun z => v z = v y).card:ℝ)) ∧
    ∀ p, P.mass p = if ∀ x, v (p x) = u x then w else 0

theorem Blocks.symmetry (h : Blocks P A) : RightSymmetry P A := by
  obtain ⟨D,u,v,w,hb,he⟩ := h
  intro y
  refine ⟨_,hb y,?_⟩
  intro z hz p
  have hzy : v z = v y := (mem_filter.mp hz).2
  have swap (x) : v (Equiv.swap y z x) = v x := by
    by_cases hy : x = y
    · rw [hy, Equiv.swap_apply_left, hzy]
    by_cases ht : x = z
    · rw [ht, Equiv.swap_apply_right, hzy]
    rw [Equiv.swap_apply_of_ne_of_ne hy ht]
  rw [he, he p]
  simp only [Equiv.trans_apply, swap]

variable {l : Filter ℕ} {k : ℕ → ℕ} {law : (n : ℕ) → Law (Pairing n r)}

/-- The spectral data of the catalogue and the Poisson cycle theorem for
the true base are external inputs. Type sizes may depend on that base. -/
structure CoverInput (law : (n : ℕ) → Law (Pairing n r)) (μ : Means) (l : Filter ℕ) : Prop where
  blocks : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in l, Blocks (law n) A
  cycles : ∃ c : ℝ, 0 < c ∧ ∃ δ : ℕ → ℝ, Tendsto δ l (𝓝 0) ∧
    ∀ᶠ (n : ℕ) in l, ∀ m : ℕ, 2*(m:ℝ) ≤ c * Real.log n →
      eventMass (law n) {p | ¬ CleanSimple p m} ≤ δ n ∧
      NearLaw (law n) (fun p => inventory p m) (productLaw μ m) (δ n)

theorem CoverInput.local_input {μ : Means} (co : CoverInput law μ l) (hl : l ≤ atTop)
    (hk : Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0)) : LocalInput law μ k l := by
  obtain ⟨A,hA,hb⟩ := co.blocks
  refine ⟨⟨A,hA,?_⟩,co.cycles⟩
  have hs := (hk.const_mul A).eventually (gt_mem_nhds (show A*0 < 1 by simp))
  filter_upwards [hb,hs,(eventually_ge_atTop 1).filter_mono hl] with n hn ht hp
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  change A * ((k n:ℝ)/n) < 1 at ht
  rw [← mul_div_assoc, div_lt_iff₀ hpos, one_mul] at ht
  exact hn.symmetry.image_bound hp hA ht.le

theorem cover_recovery (hr : 3 ≤ r) (hl : l ≤ atTop) (H : ℕ → Profile ((r:ℝ)-1) 1)
    (h : ℕ) (hg : Tendsto k l atTop) (hk : Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0))
    (co : CoverInput law (H h).means l) :
    Tendsto (fun n => error (fun i => (H i).adj) (fun i => (H i).means)
      (range (n+1)) h (law n) (k n) (depth n r (k n)) (fun p => observation p (k n)))
      l (𝓝 0) :=
  local_recovery hr hl H h hg hk (co.local_input hl hk)


def budget (k B : ℕ → ℕ) (n : ℕ) := ⌊precisionRatio n (k n) (B n)⌋₊

theorem cover_recovery_bits (hr : 3 ≤ r) (hl : l ≤ atTop) (H : ℕ → Profile ((r:ℝ)-1) 1)
    (h : ℕ) (hg : Tendsto k l atTop) (hk : Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0))
    (co : CoverInput law (H h).means l) (valid : ℕ → ℕ → Prop) (B : ℕ → ℕ)
    (hh : ∀ᶠ n in l, valid n h)
    (hpair : ∀ i, (H i).adj ≠ (H h).adj → ∀ t : ℕ,
      ∀ᶠ n in l, valid n i → (t:ℝ) ≤ precisionRatio n (k n) (B n))
    (z : (n : ℕ) → Pairing n r → ℝ)
    (hz : ∀ᶠ n in l, ∀ p, |z n p - observation p (k n)| ≤
      1 / (2:ℝ)^(B n) * observation p (k n)) :
    Tendsto (fun n => error (fun i => (H i).adj) (fun i => (H i).means)
      (candidateList (valid n) (budget k B n)) h (law n) (k n)
      (limited n r (k n) (budget k B n)) (z n)) l (𝓝 0) := by
  obtain ⟨S,hS,ht⟩ := (co.local_input hl hk).tight hr hl hk
  obtain ⟨c,hc,δ,hδ,ha⟩ := co.cycles
  let m := fun n => limited n r (k n) (budget k B n)
  have hx : ∀ᶠ n in l, (2:ℝ)*(m n:ℝ) ≤ c*Real.log n := by
    filter_upwards [depth_window hr hl hg hk hc] with n hn
    exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (show m n ≤ depth n r (k n) from min_le_left _ _)) (by norm_num : (0:ℝ) ≤ 2)) hn
  have hu := (ha.and hx).mono (fun n hn => hn.1 (m n) hn.2)
  refine recover_perturbed hr hl H valid h law k (budget k B) z hg hk hh ?_ ?_ hS ht
    (squeeze_zero' (Eventually.of_forall fun _ => event_nonneg _ _) (hu.mono fun _ h => h.1) hδ)
    δ hδ (hu.mono fun _ h => h.2)
  · exact fun i hi t => (hpair i hi t).mono fun n hn hv => Nat.le_floor (hn hv)
  · filter_upwards [hz, tendsto_atTop.1 hg 1,(eventually_ge_atTop 1).filter_mono hl,
      hk.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn hn' hn'' hv
    have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [div_lt_iff₀ hp, one_mul] at hv
    have he : k n < n := by exact_mod_cast hv
    exact fun p => (hn p).trans (mul_le_mul_of_nonneg_right (bit_cap hn' he (B n))
      (show 0 ≤ observation p (k n) from Nat.cast_nonneg _))

end Virial.RandomMatching.Inverse
