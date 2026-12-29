import Virial.RandomNoiseSymmetry

/-! Exact disintegration over exposed slots. Given the two exposed sets,
the retained bijections can be resampled within types, independently
of the one uniform matching between the exposed sets. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r b N : ℕ} {u v : Stub n r → Fin b}
  {P : Law (Pairing n r)} {D : EdgeSet n r}

def pooled (u : Stub n r → Fin b) (D : EdgeSet n r) (x : Stub n r) :=
  if x ∈ D then none else some (u x)

theorem compatible {p q : Pairing n r} (h : q ∈ fiber (pooled u D) p) :
    ∃ σ : Pairing n r, (∀ x, u (σ x) = u x) ∧ (∀ x, x ∉ D → q x = p (σ x)) := by
  let t := q.trans p.symm
  have ht (x) : pooled u D (t x) = pooled u D x := by
    simpa only [t,Equiv.trans_apply,q.symm_apply_apply] using (mem_fiber.mp h (q x)).symm
  have hm (x) : t x ∈ D ↔ x ∈ D := by
    have he := ht x
    by_cases ha : x ∈ D <;> by_cases hb : t x ∈ D <;> simp [pooled,ha,hb] at he ⊢
  let g := fun x => if x ∈ D then x else t x
  have hi : Function.Injective g := by
    intro x y e
    unfold g at e
    split_ifs at e with hx hy hy
    · exact e
    · exact ((hm y).not.mpr hy (e ▸ hx)).elim
    · exact ((hm x).not.mpr hx (e.symm ▸ hy)).elim
    · exact t.injective e
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi),?_,?_⟩
  · intro x
    change u (g x) = u x
    by_cases hx : x ∈ D
    · simp [g,hx]
    have he := ht x
    simpa [pooled,g,hx,mt (hm x).mp hx] using he
  · intro x hx
    change q x = p (g x)
    simp [g,hx,t]

theorem pool_invariant (h : Uniform P u v N) (D : EdgeSet n r) (p q : Pairing n r)
    (hf : q ∈ fiber (pooled u D) p) :
    (mix P (rematch D)).mass q = (mix P (rematch D)).mass p := by
  obtain ⟨σ,ht,he⟩ := compatible hf
  obtain ⟨w,hw⟩ := h.flat
  change (∑ z, P.mass z * (rematch D z).mass q) = _
  rw [← Equiv.sum_comp (pre σ)]
  refine sum_congr rfl fun z _ => ?_
  have hu : (∀ x, v (pre σ z x) = u x) ↔ ∀ x, v (z x) = u x := by
    change (∀ x, v (z (σ x)) = u x) ↔ _
    exact ⟨fun H x => by obtain ⟨y,rfl⟩ := σ.surjective x; rw [H,ht],
      fun H x => (H (σ x)).trans (ht x)⟩
  have hn : (∀ x, x ∉ D → q x = pre σ z x) ↔ ∀ x, x ∉ D → p x = z x := by
    have hd (x) (hx : x ∉ D) : σ x ∉ D := by
      have e := mem_fiber.mp hf (q x)
      rw [q.symm_apply_apply,he x hx,p.symm_apply_apply] at e
      intro hy
      simp [pooled,hx,hy] at e
    have eq : (Dᶜ).image σ = Dᶜ := by
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact mem_compl.mpr (hd x (mem_compl.mp hx))
      · rw [card_image_of_injective _ σ.injective]
    constructor
    · intro H x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (show x ∈ (Dᶜ).image σ by rw [eq]; exact mem_compl.mpr hx)
      exact (he y (mem_compl.mp hy)).symm.trans (H y (mem_compl.mp hy))
    · intro H x hx
      exact (he x hx).trans (H _ (hd x hx))
  rw [hw,hw,hu,rematch_mass,rematch_mass,hn]

theorem pool_refines {p q : Pairing n r} (h : (rematch D p).mass q ≠ 0)
    (u : Stub n r → Fin b) : q ∈ fiber (pooled u D) p := by
  have e := (scatter_pos (exposed D) p q).mp
    (lt_of_le_of_ne (by exact (rematch D p).nonneg q) (Ne.symm h))
  apply mem_fiber.mpr
  intro y
  have hh := congrArg (Option.map u) (mem_fiber.mp e y)
  simpa [pooled,exposed,apply_ite] using hh

theorem pool_identity (h : Uniform P u v N) (D : EdgeSet n r) :
    mix P (rematch D) = mix P (scatter (pooled u D)) := by
  conv_lhs => rw [← scatter_stationary (pooled u D) (pool_invariant h D)]
  apply law_ext
  intro y
  change expectation (mix P (rematch D)) (fun q => (scatter (pooled u D) q).mass y) = _
  rw [mix_sum]
  refine sum_congr rfl fun p _ => ?_
  apply congrArg (P.mass p * ·)
  calc
    _ = ∑ q, (rematch D p).mass q * (scatter (pooled u D) p).mass y := by
      refine sum_congr rfl fun q _ => ?_
      by_cases he : (rematch D p).mass q = 0
      · simp [he]
      rw [scatter_eq (pool_refines he u)]
    _ = _ := by rw [← sum_mul,Lift.total,one_mul]

end Virial.RandomMatching.Inverse.Noise
