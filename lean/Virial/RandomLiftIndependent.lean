import Virial.RandomLiftUniform
import Mathlib.Data.Fintype.BigOperators

/-! The flat law on allowed matchings is exactly one independent
uniform bijection per type, including the unique map on an empty type. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation

variable {n r D N : ℕ} {P : Law (Pairing n r)} {u v : Stub n r → Fin D}

abbrev Piece (u v : Stub n r → Fin D) (i : Fin D) :=
  {x // u x = i} ≃ {y // v y = i}

abbrev Choices (u v : Stub n r → Fin D) := ∀ i, Piece u v i

def output (f : Choices u v) (x : Stub n r) := (f (u x) ⟨x,rfl⟩).val

theorem output_val (f : Choices u v) (i : Fin D) (x : {x // u x = i}) :
    output f x.val = (f i x).val := by
  obtain ⟨x,rfl⟩ := x
  rfl

theorem output_type (f : Choices u v) (x : Stub n r) : v (output f x) = u x :=
  (f _ ⟨x,rfl⟩).property

theorem output_inj (f : Choices u v) : Function.Injective (output f) := by
  intro x y h
  have he : u y = u x := (output_type f y).symm.trans (by rw [← h]; exact output_type f x)
  let z : {a // u a = u x} := ⟨y,he⟩
  have ht : f _ ⟨x,rfl⟩ = f (u x) z :=
    Subtype.ext (h.trans (output_val f _ z))
  exact congrArg Subtype.val ((f _).injective ht)

def draw (f : Choices u v) : Pairing n r :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (output_inj f))

def pieces (p : Pairing n r) (hp : ∀ x, v (p x) = u x) : Choices u v :=
  fun i => {
    toFun := fun x => ⟨p x.val,(hp _).trans x.property⟩
    invFun := fun y => ⟨p.symm y.val,by rw [← hp,p.apply_symm_apply,y.property]⟩
    left_inv := fun x => Subtype.ext (p.symm_apply_apply _)
    right_inv := fun y => Subtype.ext (p.apply_symm_apply _) }

theorem count_choices (u v : Stub n r → Fin D) :
    (types u v).card = Fintype.card (Choices u v) := by
  symm
  rw [← card_univ]
  refine card_bij (fun f _ => draw f) (fun f _ => typed.mpr (output_type f)) ?_ ?_
  · intro f _ g _ he
    funext i
    apply Equiv.ext
    intro x
    apply Subtype.ext
    rw [← output_val,← output_val]
    exact DFunLike.congr_fun he x.val
  · intro p hp
    exact ⟨pieces p (typed.mp hp),mem_univ _,by apply Equiv.ext; intro x; rfl⟩

theorem Uniform.independent (h : Uniform P u v N) (f : Choices u v) :
    P.mass (draw f) = ∏ i, ((Fintype.card (Piece u v i)):ℝ)⁻¹ := by
  obtain ⟨w,hw⟩ := h.flat
  have he := total P
  simp only [hw] at he
  rw [← sum_filter,sum_const,nsmul_eq_mul] at he
  change ((types u v).card:ℝ) * w = 1 at he
  rw [count_choices,Fintype.card_pi,Nat.cast_prod] at he
  rw [hw,if_pos (show ∀ x, v (draw f x) = u x from output_type f),prod_inv_distrib]
  let a := ∏ i, ((Fintype.card (Piece u v i)):ℝ)
  change a*w = 1 at he
  change w = a⁻¹
  have hz : a ≠ 0 := by intro h₀; rw [h₀,zero_mul] at he; norm_num at he
  apply mul_left_cancel₀ hz
  rw [he,mul_inv_cancel₀ hz]

end Virial.RandomMatching.Inverse.Lift
