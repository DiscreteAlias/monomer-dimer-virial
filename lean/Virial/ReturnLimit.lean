import Virial.FirstHit
import Virial.RootLaw

/-! Passing from the bridge induction to the physical Green function. -/
noncomputable section
namespace Virial.FirstReturn
open Crystal Spectral Filter MeasureTheory
open scoped Topology

variable {X : Type*} [DecidableEq X] {n : ℕ} {w : Wiring X n}
  {r : Port X n} {l : List (Port X n)} {M : Model} {U : TreeSpace (Port X n)}
  {B E : ℝ}

theorem Solution.depart (hu : Solution (children w.graph r) M.z U) (ref : Reference M n)
    (hb : 0 ≤ B) (ha : Allowance M w false B) {ex : Bool} (he : Allowance M w ex E)
    (k : ℕ) (hv : Valid w.graph r l) (H : History M r l ∅ 0 (ctr (tip r l)))
    (hp : Passage r l (ctr (tip r l)) ex) :
    Bridge M w r U l (rad (M.tail n B k + E)) := by
  have hh := hu.follow ref hb ha k hv H.record
  rw [hit_add] at hh
  have h := hh.discard (he.bound hp ∅ k)
  rwa [hit_zero, zero_add] at h

theorem Solution.finite (hu : Solution (children w.graph r) M.z U) (ref : Reference M n)
    (hb : 0 ≤ B) (ha : Allowance M w false B) (he : Allowance M w true E) (k : ℕ) :
    ‖U [] - M.G‖ ≤ ‖M.G‖^2 * (M.tail n B k + E + M.Z n * (M.tail n B k + B)) := by
  have H : History M r [] ∅ 0 (ctr r) := by
    constructor <;> simp [seen]
  have hv : Valid w.graph r [] := by simp [Valid]
  have hp : Passage r [] (ctr (tip r [])) true := ⟨rfl,rfl⟩
  have h₀ := hu.depart ref hb ha he k hv H hp M.G
  have hx : Exits M w r U ∅ 0 (ctr r) (fun _ => rad (M.tail n B k + B)) := by
    intro l i hl ht HH hh
    exact hu.depart ref hb ha ha k hl (by rw [ht]; exact HH) (by rw [ht]; exact hh)
  have hf (b : Bool) : free r [] (ctr r) b = (half n b).erase (label r) := by
    ext i
    have hi : site (ctr r) i = r ↔ i = label r :=
      ⟨fun h => congrArg label h, fun h => by rw [h,site_ctr]⟩
    simp [seen,hi,and_comm]
  have h₁ : free r [] (ctr r) (!(label r).1) = half n (!(label r).1) := by
    rw [hf, Finset.erase_eq_of_notMem (by simp)]
  have h₂ := hf (label r).1
  have h₃ : label r ∈ half n (label r).1 := mem_half.mpr rfl
  have ht := hu.expand ref hx (2*n-1) 0 (label r) hv rfl H (by omega)
    (by rw [h₁, card_half]; omega)
    (by rw [h₂, Finset.card_erase_of_mem h₃, card_half]; omega)
    1 M.G M.h (rad (M.tail n B k + E)) h₀ (by rw [h₁,card_half]; exact ref.root)
  rw [prior_nil, internal, h₁, h₂, Finset.card_erase_of_mem h₃, card_half,
    card_half, ← gather_eq, gather_rad] at ht
  change Cover (U []) 1 M.G 1
    (scale M.G (rad (M.tail n B k + E) + rad (M.Z n * (M.tail n B k + B)))) at ht
  simpa [Cover, scale, rad, flow] using ht

/-- All later departures have the ordinary budget. Only the root's
immediate departure needs the exceptional one. -/
theorem Solution.limit (hu : Solution (children w.graph r) M.z U) (ref : Reference M n)
    (hr : M.ratio n < 1) (hb : 0 ≤ B) (ha : Allowance M w false B)
    (he : Allowance M w true E) :
    ‖U [] - M.G‖ ≤ ‖M.G‖^2 * (E + (M.prefactor n - 1)*B) := by
  have ht := tail_limit hr B
  have hl := ((ht.add_const E).add ((ht.add_const B).const_mul (M.Z n))).const_mul (‖M.G‖^2)
  refine (ge_of_tendsto hl (Eventually.of_forall fun k => hu.finite ref hb ha he k)).trans_eq ?_
  unfold Model.prefactor
  have hn := (sub_pos.mpr hr).ne'
  congr 1
  field_simp
  ring

variable {A : TreeSpace (Port X n) →L[ℂ] TreeSpace (Port X n)} {μ : Measure ℝ}

def Model.error (M : Model) (n : ℕ) (B E : ℝ) :=
  ‖M.z‖ * ‖M.G‖^2 * (E + (M.prefactor n - 1)*B)

/-- Density of the actual infinite path tree versus the reference.
No residual estimate or tree cut hypothesis is an input. -/
theorem density_bound (law : RootLaw w.graph r n A μ) (ref : Reference M n)
    (hz : 0 < M.z.im) (hr : M.ratio n < 1) (hb : 0 ≤ B)
    (ha : Allowance M w false B) (he : Allowance M w true E) :
    ‖g A M.z - (1 - M.z*M.G)‖ ≤ M.error n B E := by
  have hu := solution law.selfAdjoint law.adjacency hz
  have hh := hu.limit ref hr hb ha he
  have hg : green A (root (Port X n)) M.z = resolvent A M.z (root (Port X n)) [] := by
    simp [green, root, lp.inner_single_left]
  rw [g, hg, sub_sub_sub_cancel_left, ← mul_sub, norm_mul, norm_sub_rev,
    Model.error, mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)

end Virial.FirstReturn
