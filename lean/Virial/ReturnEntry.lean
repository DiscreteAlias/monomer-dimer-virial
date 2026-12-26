import Virial.ReturnBlock
import Virial.ReturnPrefix

/-! Entering a genuinely fresh block, or stopping at the artificial frontier. -/
noncomputable section
namespace Virial.FirstReturn
open Crystal Spectral

variable {X : Type*} [DecidableEq X] {n : ℕ} {w : Wiring X n}
  {r y : Port X n} {l : List (Port X n)} {M : Model} {U : TreeSpace (Port X n)}
  {S : Finset (Center X)} {D : Port X n → Disk}

theorem safe_rad {b : ℝ} (hb : 0 ≤ b) : Safe (rad b) := by simpa [Safe, rad] using hb

theorem Bridge.weaken {d e : Disk} (hb : Bridge M w r U l d) (he : Safe e) :
    Bridge M w r U l (d+e) := fun f => (hb f).weaken he

theorem Solution.frontier (hu : Solution (children w.graph r) M.z U)
    (hv : Valid w.graph r l) : Bridge M w r U l (rad M.trunc) := by
  intro f
  let x := w.mate (tip r l)
  let a := atom M.z.im 0 (-1)
  have he : ‖a.1‖ = a.2 := atom_zero hu.upper _
  have hv' : a.2 + a.2 = (1:ℝ) / M.z.im := by
    have ht := hu.upper
    simp [a, atom]
    <;> field_simp
    <;> ring
  have ha : Cover (external w r U l) (U l) (f*0) f (scale f a) := by
    simp only [a, scale_atom, mul_zero, mul_neg, mul_one, external]
    by_cases hx : x ∈ seen r l
    · rw [if_pos hx]
      simp only [Cover, flow, sub_zero, sub_self, mul_zero, zero_mul, zero_add,
        map_zero, Complex.zero_im, add_zero]
      exact (atom_zero hu.upper _).le
    · have hc : x ∈ children w.graph r l :=
        mem_children.mpr (by rw [Valid]; exact ⟨hv,Or.inr rfl,hx⟩)
      rw [if_neg hx]
      simpa only [prior_child hc] using hu.terminal (degree_bound w r) (x::l) f
  let d := missing M.z M.h
  refine ⟨0,a,(-(d.1 + a.1), M.trunc-(d.2+a.2)),ha,?_,?_⟩
  · change ‖-(d.1 + a.1)‖ ≤ M.trunc-(d.2+a.2)
    rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    change _ ≤ ‖d.1‖ + |d.2| + |1/M.z.im| - _
    linarith only [he, hv', le_abs_self d.2, le_abs_self (1/M.z.im)]
  · rw [sub_zero]
    change rad M.trunc = d + a + _
    apply Prod.ext <;> simp [rad] <;> ring

theorem free_entry (hy : ∀ i, site (ctr y) i ∉ seen r l) (b : Bool) :
    free r (y::l) (ctr y) b = (half n b).erase (label y) := by
  ext i
  have hi : site (ctr y) i = y ↔ i = label y :=
    ⟨fun h => congrArg label h, fun h => by rw [h, site_ctr]⟩
  simp [seen_step, hi, hy, and_comm]

/-- No outgoing bridge at the entrance site. -/
theorem Solution.arrival (hu : Solution (children w.graph r) M.z U) (ref : Reference M n)
    (hv : Valid w.graph r l) (hy : y = w.mate (tip r l))
    (hf : ∀ i, site (ctr y) i ∉ seen r l) (H : History M r (y::l) S D (ctr y))
    {d : Color n → Disk} (hex : Exits M w r U S D (ctr y) d) :
    Bridge M w r U l (gather (M.turns n) (label y) d) := by
  have hn : y ∉ seen r l := hf (label y)
  have hc : y ∈ children w.graph r l :=
    mem_children.mpr (by rw [Valid]; exact ⟨hv,Or.inr hy,hn⟩)
  have h₁ : free r (y::l) (ctr y) (!(label y).1) = half n (!(label y).1) := by
    rw [free_entry hf, Finset.erase_eq_of_notMem (by simp)]
  have h₂ := free_entry hf (label y).1
  have h₃ := (mem_half (i:=label y) (b:=(label y).1)).mpr rfl
  have hm : external w r U (y::l) = 0 := by
    have hh : w.mate y ∈ seen r (y::l) := by
      rw [seen_step, hy, w.twice]; exact Finset.mem_insert_of_mem (tip_mem _ _)
    exact if_pos hh
  intro f
  have hp : Pays M.z.im 0 (external w r U (y::l)) (U (y::l)) (f*M.h) 0 := by
    rw [hm]
    apply Pays.fresh
    simp [Cover, flow, scale]
  have hi := hu.expand ref hex (2*n-1) 0 (label y) (mem_children.mp hc) rfl H
    (by omega) (by rw [h₁, card_half]; omega)
    (by rw [h₂, Finset.card_erase_of_mem h₃, card_half]; omega)
    f (f*M.h) 0 0 hp (by rw [h₁, card_half]; linear_combination f * ref.entry)
  rw [prior_child hc, zero_add, internal, h₁, h₂, Finset.card_erase_of_mem h₃, card_half,
    card_half, ← gather_eq, ← scale_scale] at hi
  rw [Model.turns, weights, gather_scale]
  have hx : external w r U l = U (y::l) := by simp only [external, ← hy, if_neg hn]
  rw [hx]
  exact Pays.fresh hi

end Virial.FirstReturn
