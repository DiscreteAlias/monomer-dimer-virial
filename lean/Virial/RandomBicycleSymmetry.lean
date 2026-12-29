import Virial.RandomLiftCanonical

/-! The canonical chart has N different translates of any marked row.
Only a swap of two rows on one side is needed, with ports held fixed. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle
open Inverse Inverse.Bass Inverse.Lift Inverse.Estimation

variable {n N : ℕ} {F : Base 9} (C : Chart F n N)

def nbrAt (F : Base 9) (x : Fin F.order) (i : Fin 9) :=
  ((Fintype.equivOfCardEq (show Fintype.card (Fin 9) = Fintype.card (F.graph.neighborSet x)
      by rw [Fintype.card_fin,F.graph.card_neighborSet_eq_degree,F.regular.degree_eq])) i).val

theorem near_eq {x y : Row n} (h : C.vertex x = C.vertex y) (i : Fin 9) :
    C.near x i = C.near y i := by
  change nbrAt F (C.vertex x) i = nbrAt F (C.vertex y) i
  rw [h]

theorem common_side {x y : Row n} (he : C.vertex x = C.vertex y) :
    (∃ i j, x = .inl i ∧ y = .inl j) ∨ (∃ i j, x = .inr i ∧ y = .inr j) := by
  obtain ⟨z,hz⟩ := C.coords.surjective (C.near x 0,C.sheet x)
  have hv : C.vertex z = C.near x 0 := congrArg Prod.fst hz
  have hx : F.graph.Adj (C.vertex x) (C.vertex z) := hv.symm ▸ C.valid x 0
  have hy : F.graph.Adj (C.vertex y) (C.vertex z) := he ▸ hx
  have h1 := C.sides x z hx
  have h2 := C.sides y z hy
  cases x <;> cases y <;> cases z <;> simp_all [Inverse.Lift.cross]

theorem row_swap {f : Fin n → Fin F.order} {i j : Fin n} (he : f i = f j) (x : Fin n) :
    f (Equiv.swap i j x) = f x := by
  by_cases h : x = i
  · rw [h,Equiv.swap_apply_left,he]
  by_cases h' : x = j
  · rw [h',Equiv.swap_apply_right,he]
  rw [Equiv.swap_apply_of_ne_of_ne h h']

theorem chart_swap {x y : Row n} (he : C.vertex x = C.vertex y) :
    ∃ e f : Equiv.Perm (Fin n), Equiv.sumCongr e f x = y ∧
      (∀ i, C.vertex (.inl (e i)) = C.vertex (.inl i)) ∧
      (∀ i, C.vertex (.inr (f i)) = C.vertex (.inr i)) := by
  rcases common_side C he with ⟨i,j,rfl,rfl⟩|⟨i,j,rfl,rfl⟩
  · exact ⟨Equiv.swap i j,Equiv.refl _,congrArg Sum.inl (Equiv.swap_apply_left i j),
      row_swap (f := fun k => C.vertex (.inl k)) (i := i) (j := j) he,fun _ => rfl⟩
  · exact ⟨Equiv.refl _,Equiv.swap i j,congrArg Sum.inr (Equiv.swap_apply_left i j),
      (fun _ => rfl),row_swap (f := fun k => C.vertex (.inr k)) (i := i) (j := j) he⟩

def sameFiber (x : Row n) := univ.image (fun z : Fin N => C.coords.symm (C.vertex x,z))

theorem sameFiber_card (x : Row n) : (sameFiber C x).card = N := by
  have hi : Function.Injective (fun z : Fin N => C.coords.symm (C.vertex x,z)) :=
    fun _ _ he => congrArg Prod.snd (C.coords.symm.injective he)
  rw [sameFiber,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

theorem sameFiber_vertex {x y : Row n} (hy : y ∈ sameFiber C x) : C.vertex x = C.vertex y := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp hy
  simp [Chart.vertex]

end Virial.RandomMatching.Bicycle
