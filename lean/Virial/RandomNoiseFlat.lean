import Virial.RandomNoiseSizes
import Virial.RandomNoisePool
import Virial.RandomNoisePoolMatrix

/-! Represent a conditional pairing by matching left and right labels in the same finite type. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r d : ℕ} {u v : Stub n r → Fin d} {p : Pairing n r} {A : ℝ}

theorem marked_right (h : ∀ x, v (p x) = u x) (D : EdgeSet n r) (x : Stub n r) :
    markLabel v p.symm D (p x) = markLabel u (Equiv.refl _) D x := by
  simp [markLabel,zero_ne_next,h]

theorem mark_iff (D : EdgeSet n r) (x y : Stub n r) :
    markLabel u (Equiv.refl _) D x = markLabel u (Equiv.refl _) D y ↔
      pooled u D x = pooled u D y := by
  by_cases hx : x ∈ D <;> by_cases hy : y ∈ D <;> simp [pooled,markLabel,zero_ne_next,hx,hy]

theorem pooled_large (D : EdgeSet n r) (h : large (markLabel u (Equiv.refl _) D) A) :
    large (pooled u D) A := by
  intro x
  simpa only [mark_iff] using h x

theorem marked_flat (h : ∀ x, v (p x) = u x) (D : EdgeSet n r) :
    ∃ w : ℝ, ∀ q, (scatter (pooled u D) p).mass q =
      if ∀ x, markLabel v p.symm D (q x) = markLabel u (Equiv.refl _) D x then w else 0 := by
  refine ⟨((fiber (pooled u D) p).card:ℝ)⁻¹,fun q => ?_⟩
  have he : q ∈ fiber (pooled u D) p ↔
      ∀ x, markLabel v p.symm D (q x) = markLabel u (Equiv.refl _) D x := by
    rw [mem_fiber]
    have hh (y) : markLabel v p.symm D y = markLabel u (Equiv.refl _) D (p.symm y) := by
      simpa only [p.apply_symm_apply] using marked_right h D (p.symm y)
    simp only [hh,mark_iff]
    constructor
    · intro H x
      simpa using (H (q x)).symm
    · intro H y
      simpa using (H (q.symm y)).symm
  simp only [scatter,uniform,he]

theorem dummy_flat {P : Law (Pairing n r)} {N : ℕ} (h : Uniform P u v N)
    (hg : 2*(n:ℝ) ≤ A*N) :
    large (withDummy v) A ∧ ∃ w : ℝ, ∀ q, P.mass q =
      if ∀ x, withDummy v (q x) = withDummy u x then w else 0 := by
  constructor
  · intro y
    change 2*(n:ℝ) ≤ A * pop (withDummy v) (v y).succ
    rw [pop_succ,pop,h.card]
    exact hg
  · simpa only [withDummy,Fin.succ_inj] using h.flat

end Virial.RandomMatching.Inverse.Noise
