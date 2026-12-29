import Virial.RandomNoiseKernel

/-! Deleting a uniform subset of edges (identified by left stubs) and
uniformly rematching the exposed endpoints. The normalization is on
labelled bijections, including those that put back old edges. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r : ℕ} {X : Type} [DecidableEq X]

def fiber (f : Stub n r → X) (p : Pairing n r) :=
  univ.filter fun q : Pairing n r => ∀ y, f (q.symm y) = f (p.symm y)

def scatter (f : Stub n r → X) (p : Pairing n r) : Law (Pairing n r) :=
  uniform (fiber f p) ⟨p,by simp [fiber]⟩

theorem mem_fiber {f : Stub n r → X} {p q : Pairing n r} :
    q ∈ fiber f p ↔ ∀ y, f (q.symm y) = f (p.symm y) := by simp [fiber]

theorem fiber_eq {f : Stub n r → X} {p q : Pairing n r} (h : q ∈ fiber f p) :
    fiber f q = fiber f p := by
  ext t
  simp only [mem_fiber,(mem_fiber.mp h)]

theorem scatter_eq {f : Stub n r → X} {p q : Pairing n r} (h : q ∈ fiber f p) :
    scatter f q = scatter f p := by
  have hh := fiber_eq h
  unfold scatter
  simp only [hh]

theorem symm_mem {f : Stub n r → X} {p q : Pairing n r} :
    q ∈ fiber f p ↔ p ∈ fiber f q := by
  simp only [mem_fiber]
  exact ⟨fun h y => (h y).symm,fun h y => (h y).symm⟩

theorem scatter_pos (f : Stub n r → X) (p q : Pairing n r) :
    0 < (scatter f p).mass q ↔ q ∈ fiber f p := by
  have hc : 0 < ((fiber f p).card:ℝ) := by
    exact_mod_cast card_pos.mpr (show (fiber f p).Nonempty from ⟨p,by simp [fiber]⟩)
  by_cases h : q ∈ fiber f p
  · exact ⟨fun _ => h,fun _ => by
      simp only [scatter,uniform,if_pos h]
      exact inv_pos.mpr hc⟩
  · simp [scatter,uniform,h]

def exposed (D : EdgeSet n r) (x : Stub n r) := if x ∈ D then none else some x

def rematch (D : EdgeSet n r) := scatter (exposed D)

theorem rematch_support (D : EdgeSet n r) (p q : Pairing n r) :
    0 < (rematch D p).mass q ↔ ∀ x, x ∉ D → q x = p x := by
  rw [rematch,scatter_pos,mem_fiber]
  constructor
  · intro h x hx
    have e := h (p x)
    rw [p.symm_apply_apply,exposed,exposed,if_neg hx] at e
    split at e
    · contradiction
    · exact q.symm.injective (by rw [q.symm_apply_apply,Option.some.inj e])
  · intro h y
    by_cases hp : p.symm y ∈ D
    · have hq : q.symm y ∈ D := by
        by_contra ht
        have hh := h _ ht
        rw [q.apply_symm_apply] at hh
        exact ht (by rw [← p.symm_apply_apply (q.symm y),← hh]; exact hp)
      simp [exposed,hp,hq]
    · have hh := h _ hp
      rw [p.apply_symm_apply] at hh
      have he : q.symm y = p.symm y := q.injective (by rw [q.apply_symm_apply,hh])
      rw [he]

def deletions (n r t : ℕ) (ht : t ≤ n*r) : Law (EdgeSet n r) :=
  uniform (univ.powersetCard t) (powersetCard_nonempty.mpr (by simpa [Stub] using ht))

theorem deletion_size {t : ℕ} {ht : t ≤ n*r} {D : EdgeSet n r}
    (h : (deletions n r t ht).mass D ≠ 0) : D.card = t := by
  by_contra hn
  exact h (by simp [deletions,uniform,hn])

def raw (P : Law (Pairing n r)) (t : ℕ) (ht : t ≤ n*r) :=
  mix (deletions n r t ht) fun D => mix P (rematch D)

def removed (n r : ℕ) (a : ℝ) := ⌊(1-a) * ((n*r:ℕ):ℝ)⌋₊

theorem removed_le (n r : ℕ) {a : ℝ} (ha : 0 ≤ a) : removed n r a ≤ n*r := by
  have h := Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg (n*r) (α := ℝ))
    (show 1-a ≤ 1 by linarith))
  rw [Nat.floor_natCast] at h
  exact h

def before (P : Law (Pairing n r)) {a : ℝ} (ha : 0 ≤ a) :=
  raw P (removed n r a) (removed_le n r ha)

end Virial.RandomMatching.Inverse.Noise
