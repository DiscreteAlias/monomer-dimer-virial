import Virial.RandomNoiseSampling

/-! Transporting the labelled sampling law. Right symmetry is used before
conditioning, where it is preserved by deletion and rematching. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r : ℕ} {X : Type} [DecidableEq X]

def post (σ : Pairing n r) : Equiv.Perm (Pairing n r) :=
  ⟨fun p => p.trans σ,fun p => p.trans σ.symm,
   by intro p; ext x <;> simp,by intro p; ext x <;> simp⟩

def pre (σ : Pairing n r) : Equiv.Perm (Pairing n r) :=
  ⟨fun p => σ.trans p,fun p => σ.symm.trans p,
   by intro p; ext x <;> simp,by intro p; ext x <;> simp⟩

theorem fiber_card (f : Stub n r → X) (p q : Pairing n r) :
    (fiber f p).card = (fiber f q).card := by
  let σ := p.symm.trans q
  have hp : post σ p = q := by
    apply Equiv.ext; intro x
    simp [post,σ]
  have eq : (fiber f p).image (post σ) = fiber f q := by
    ext t
    obtain ⟨w,rfl⟩ := (post σ).surjective t
    rw [show post σ w ∈ (fiber f p).image (post σ) ↔ w ∈ fiber f p by
      simp only [mem_image,(post σ).injective.eq_iff,exists_eq_right], ← hp, mem_fiber,mem_fiber]
    change (∀ y, f (w.symm y) = f (p.symm y)) ↔
      (∀ y, f (w.symm (σ.symm y)) = f (p.symm (σ.symm y)))
    exact ⟨fun h y => h _,fun h y => by simpa using h (σ y)⟩
  rw [← eq,card_image_of_injective _ (post σ).injective]

theorem rematch_mass (D : EdgeSet n r) (p q : Pairing n r) :
    (rematch D p).mass q = if ∀ x, x ∉ D → q x = p x then
      ((fiber (exposed D) (Equiv.refl _)).card:ℝ)⁻¹ else 0 := by
  have h := rematch_support D p q
  rw [rematch,scatter_pos] at h
  simp only [rematch,scatter,uniform,h,fiber_card (exposed D) p (Equiv.refl _)]

theorem rematch_post (D : EdgeSet n r) (σ p q : Pairing n r) :
    (rematch D (post σ p)).mass (post σ q) = (rematch D p).mass q := by
  have he : (∀ x, x ∉ D → post σ q x = post σ p x) ↔ ∀ x, x ∉ D → q x = p x :=
    ⟨fun h x hx => σ.injective (h x hx),fun h x hx => congrArg σ (h x hx)⟩
  rw [rematch_mass,rematch_mass,if_congr he rfl rfl]

variable {P : Law (Pairing n r)} {A : ℝ}

theorem post_symmetry (D : EdgeSet n r) (σ : Pairing n r)
    (h : ∀ p, P.mass (p.trans σ) = P.mass p) (q : Pairing n r) :
    (mix P (rematch D)).mass (q.trans σ) = (mix P (rematch D)).mass q := by
  change (∑ p, P.mass p * (rematch D p).mass (post σ q)) = _
  rw [← Equiv.sum_comp (post σ)]
  refine sum_congr rfl fun p _ => ?_
  rw [rematch_post,show P.mass (post σ p) = P.mass p from h p]

theorem raw_symmetry (h : RightSymmetry P A) (t : ℕ) (ht : t ≤ n*r) :
    RightSymmetry (raw P t ht) A := by
  intro y
  obtain ⟨B,hB,hp⟩ := h y
  refine ⟨B,hB,?_⟩
  intro z hz q
  exact sum_congr rfl fun D _ => congrArg ((deletions n r t ht).mass D * ·)
    (post_symmetry D _ (hp z hz) q)

theorem scatter_stationary (f : Stub n r → X)
    (h : ∀ p q, q ∈ fiber f p → P.mass q = P.mass p) : mix P (scatter f) = P := by
  apply law_ext
  intro q
  calc
    _ = ∑ p, P.mass q * (scatter f q).mass p := by
      refine sum_congr rfl fun p _ => ?_
      by_cases he : q ∈ fiber f p
      · rw [h p q he]
        simp only [scatter,uniform,if_pos he,if_pos (symm_mem.mp he)]
        rw [fiber_eq he]
      · have hh : p ∉ fiber f q := mt symm_mem.mpr he
        simp [scatter,uniform,he,hh]
    _ = _ := by rw [← mul_sum,Lift.total,mul_one]

end Virial.RandomMatching.Inverse.Noise
