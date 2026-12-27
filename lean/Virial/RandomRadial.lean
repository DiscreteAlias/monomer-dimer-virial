import Virial.RandomWalk
import Virial.RandomOrbit

/-!
# Radial covariance kernels

Averaging a product over a common permutation makes it a function of the
overlap. Exchanging a point in either argument acts by the same walk.
-/
noncomputable section
open Finset
namespace Virial.RandomMatching
variable {α : Type*} [Fintype α] [DecidableEq α]

def hit (S B : Finset α) (p : Equiv.Perm α) := (S ∩ B.image p.symm).card

def covar (S T B C : Finset α) (f g : ℕ → ℝ) : ℝ :=
  ∑ p : Equiv.Perm α, f (hit S B p) * g (hit T C p)

omit [Fintype α] in
theorem hit_change (S B : Finset α) (e p : Equiv.Perm α) :
    hit (S.image e) B p = hit S B (e.trans p) := by
  have he : S.image e ∩ B.image p.symm = (S ∩ B.image (e.trans p).symm).image e := by
    rw [image_inter _ _ e.injective, image_image]
    have hf : (e ∘ (e.trans p).symm) = p.symm := by funext x; simp
    rw [hf]
  rw [hit, hit, he, card_image_of_injective _ e.injective]

theorem covar_change (S T B C : Finset α) (f g : ℕ → ℝ) (e : Equiv.Perm α) :
    covar (S.image e) (T.image e) B C f g = covar S T B C f g := by
  let E : Equiv.Perm (Equiv.Perm α) :=
    ⟨fun p => e.trans p, fun p => e.symm.trans p, by intro p; ext; simp, by intro p; ext; simp⟩
  unfold covar
  simp_rw [hit_change]
  exact Equiv.sum_comp E (fun p => f (hit S B p) * g (hit T C p))

theorem radial_exists (n : ℕ) (B C : Finset α) (f g : ℕ → ℝ) :
    ∃ h : ℕ → ℝ, ∀ S T : Finset α, S.card = n → T.card = n →
      covar S T B C f g = h (S ∩ T).card := by
  classical
  let R (t : ℕ) (a : ℝ) := ∃ S T : Finset α, S.card = n ∧ T.card = n ∧
    (S ∩ T).card = t ∧ covar S T B C f g = a
  refine ⟨fun t => if he : ∃ a, R t a then he.choose else 0, ?_⟩
  intro S T hS hT
  have he : ∃ a, R (S ∩ T).card a := ⟨_,S,T,hS,hT,rfl,rfl⟩
  simp only [dif_pos he]
  obtain ⟨U,V,hU,hV,hc,hf⟩ := he.choose_spec
  obtain ⟨p,hp,hq⟩ := orbit_equiv U V S T (hU.trans hS.symm) (hV.trans hT.symm) hc
  exact Eq.trans (by rw [← hp, ← hq, covar_change] : covar S T B C f g = covar U V B C f g) hf

theorem exchanges_congr (S : Finset α) {F G : Finset α → ℝ}
    (he : ∀ U, U.card = S.card → F U = G U) : exchanges S F = exchanges S G := by
  unfold exchanges
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [he S rfl, he _ (card_image_of_injective S (Equiv.swap x y).injective)]

theorem covar_exchanges {n : ℕ} {S T B C : Finset α} (f g : ℕ → ℝ)
    (hS : S.card = n) (hT : T.card = n) (hB : B.card = n)
    {h : ℕ → ℝ} (hr : ∀ X Y : Finset α, X.card = n → Y.card = n →
      covar X Y B C f g = h (X ∩ Y).card) :
    covar S T B C (walk (Fintype.card α) n f) g =
      walk (Fintype.card α) n h (S ∩ T).card := by
  rw [← exchanges_radial S T hS hT h]
  have he := exchanges_congr S (F := fun U => covar U T B C f g)
    (G := fun U => h (U ∩ T).card) (fun U hu => hr U T (hu.trans hS) hT)
  rw [← he]
  unfold covar
  rw [exchanges_sum S (fun p U => f (hit U B p) * g (hit T C p))]
  refine sum_congr rfl fun p _ => ?_
  have hp := (card_image_of_injective B p.symm.injective).trans hB
  unfold hit
  rw [← exchanges_radial S (B.image p.symm) hS hp f]
  simp only [exchanges, sum_mul, sub_mul]

theorem covar_symm (S T B C : Finset α) (f g : ℕ → ℝ) :
    covar S T B C f g = covar T S C B g f := by
  unfold covar
  exact sum_congr rfl fun _ _ => mul_comm _ _

end Virial.RandomMatching
