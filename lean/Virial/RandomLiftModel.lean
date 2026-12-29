import Virial.RandomLiftPorts

/-! Existence of a uniform law for a concrete edge labelling.
The edge types are ordered from the left part to the right part. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation Bass

variable {n r N D : ℕ} {F : Base r} {u v : Stub n r → Fin D}

def flatLaw (u v : Stub n r → Fin D) (ht : (types u v).Nonempty) : Law (Pairing n r) where
  mass p := if ∀ x, v (p x) = u x then ((types u v).card:ℝ)⁻¹ else 0
  nonneg p := by split <;> positivity
  total := by
    have h := hasSum_fintype (fun p : Pairing n r =>
      if ∀ x, v (p x) = u x then ((types u v).card:ℝ)⁻¹ else 0)
    have h₀ : ((types u v).card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ht).ne'
    rw [← sum_filter,sum_const,nsmul_eq_mul] at h
    have he : (↑(univ.filter fun p : Pairing n r => ∀ x, v (p x) = u x).card:ℝ) *
        ((types u v).card:ℝ)⁻¹ = 1 := mul_inv_cancel₀ h₀
    rw [he] at h
    exact h


structure Chart (F : Base r) (n N : ℕ) where
  coords : Row n ≃ Fin F.order × Fin N
  sides : ∀ x y, F.graph.Adj (coords x).1 (coords y).1 → cross x y

namespace Chart

variable (C : Chart F n N)

def vertex (x : Row n) := (C.coords x).1

def sheet (x : Row n) := (C.coords x).2

def nbr (x : Row n) : Fin r ≃ F.graph.neighborSet (C.vertex x) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,F.graph.card_neighborSet_eq_degree,
    F.regular.degree_eq])

def near (x : Row n) (a : Fin r) := (C.nbr x a).val

theorem valid (x : Row n) (a : Fin r) : F.graph.Adj (C.vertex x) (C.near x a) :=
  (C.nbr x a).property

theorem inj (x : Row n) : Function.Injective (C.near x) :=
  fun _ _ h => (C.nbr x).injective (Subtype.ext h)

def label (F : Base r) := Fintype.equivFin (Fin F.order × Fin F.order)

def source (x : Stub n r) := label F (C.vertex (.inl x.1), C.near (.inl x.1) x.2)

def target (y : Stub n r) := label F (C.near (.inr y.1) y.2,C.vertex (.inr y.1))

theorem agree (x y : Stub n r) : C.source x = C.target y ↔
    C.vertex (.inl x.1) = C.near (.inr y.1) y.2 ∧
    C.near (.inl x.1) x.2 = C.vertex (.inr y.1) := by
  rw [source,target,(label F).injective.eq_iff,Prod.mk.injEq]

theorem right (x : Row n) (a : Fin r) (z : Fin N) (hx : ∃ i, x = .inl i) :
    ∃ y : Stub n r, C.vertex (.inr y.1) = C.near x a ∧
      C.near (.inr y.1) y.2 = C.vertex x ∧ C.sheet (.inr y.1) = z := by
  obtain ⟨y,hy⟩ := C.coords.surjective (C.near x a,z)
  have h₁ : C.vertex y = C.near x a := congrArg Prod.fst hy
  have h₂ : C.sheet y = z := congrArg Prod.snd hy
  have ha : F.graph.Adj (C.vertex x) (C.vertex y) := by rw [h₁]; exact C.valid _ _
  have he := C.sides x y ha
  obtain ⟨i,rfl⟩ := hx
  cases y with
  | inl => exact False.elim he
  | inr j =>
    obtain ⟨b,hb⟩ := (C.nbr (.inr j)).surjective ⟨_,ha.symm⟩
    exact ⟨(j,b),h₁,congrArg Subtype.val hb,h₂⟩

theorem source_inj {x y : Stub n r} (he : C.source x = C.source y)
    (hs : C.sheet (.inl x.1) = C.sheet (.inl y.1)) : x = y := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  have h := (label F).injective he
  have h₁ := congrArg Prod.fst h
  have hh : i = j := Sum.inl.inj (C.coords.injective (Prod.ext h₁ hs))
  subst j
  exact Prod.ext rfl (C.inj _ (congrArg Prod.snd h))

theorem target_inj {x y : Stub n r} (he : C.target x = C.target y)
    (hs : C.sheet (.inr x.1) = C.sheet (.inr y.1)) : x = y := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  have h := (label F).injective he
  have hh : i = j := Sum.inr.inj (C.coords.injective (Prod.ext (congrArg Prod.snd h) hs))
  subst j
  exact Prod.ext rfl (C.inj _ (congrArg Prod.fst h))

theorem inhabited : (types C.source C.target).Nonempty := by
  have he (x : Stub n r) : ∃ y : Stub n r,
      C.target y = C.source x ∧ C.sheet (.inr y.1) = C.sheet (.inl x.1) := by
    obtain ⟨y,h₁,h₂,h₃⟩ := C.right (.inl x.1) x.2 (C.sheet (.inl x.1)) ⟨_,rfl⟩
    exact ⟨y,((C.agree x y).mpr ⟨h₂.symm,h₁.symm⟩).symm,h₃⟩
  choose f hf hg using he
  have hi : Function.Injective f := by
    intro x y h
    apply C.source_inj
    · rw [← hf x,← hf y,h]
    · rw [← hg x,← hg y,h]
  let p := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hi)
  exact ⟨p,typed.mpr hf⟩

theorem fiber_card (y : Stub n r) :
    (univ.filter fun z => C.target z = C.target y).card = N := by
  obtain ⟨p,hp⟩ := C.inhabited
  let x := p.symm y
  have he : C.target y = C.source x := by
    simpa only [x, p.apply_symm_apply] using (typed.mp hp (p.symm y))
  conv_rhs => rw [← Fintype.card_fin N,← card_univ]
  refine card_bij (fun z _ => C.sheet (.inr z.1)) (fun _ _ => mem_univ _) ?_ ?_
  · exact fun _ ha _ hb h => C.target_inj ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h
  · intro i _
    obtain ⟨z,h₁,h₂,h₃⟩ := C.right (.inl x.1) x.2 i ⟨_,rfl⟩
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,
      ((C.agree x z).mpr ⟨h₂.symm,h₁.symm⟩).symm.trans he.symm⟩,h₃⟩

def law := flatLaw C.source C.target C.inhabited

theorem uniform : Uniform C.law C.source C.target N :=
  ⟨C.fiber_card,((types C.source C.target).card:ℝ)⁻¹,fun _ => rfl⟩

variable [NeZero r]

def slot (x : Row n) (v : Fin F.order) : Fin r :=
  if h : F.graph.Adj (C.vertex x) v then (C.nbr x).symm ⟨v,h⟩ else 0

theorem slot_eq (x : Row n) (i : Fin r) : C.slot x (C.near x i) = i := by
  rw [slot,dif_pos (C.valid x i)]
  exact (C.nbr x).symm_apply_apply i

theorem near_slot (x : Row n) {y : Fin F.order} (h : F.graph.Adj (C.vertex x) y) :
    C.near x (C.slot x y) = y := by
  rw [slot,dif_pos h,near,(C.nbr x).apply_symm_apply]

def ports : Ports F N C.source C.target where
  chart := C.coords
  port := C.slot
  sides := C.sides
  injective := by
    intro x y z hy hz he
    exact (C.near_slot x hy).symm.trans ((congrArg (C.near x) he).trans (C.near_slot x hz))
  label := by
    intro i j a b
    rw [agree]
    change (C.vertex (.inl i) = C.near (.inr j) b ∧
      C.near (.inl i) a = C.vertex (.inr j)) ↔
      F.graph.Adj (C.vertex (.inl i)) (C.vertex (.inr j)) ∧
        a = C.slot (.inl i) (C.vertex (.inr j)) ∧ b = C.slot (.inr j) (C.vertex (.inl i))
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨by rw [← h₂]; exact C.valid _ _,by rw [← h₂,slot_eq],by rw [h₁,slot_eq]⟩
    · rintro ⟨h,rfl,rfl⟩
      exact ⟨(C.near_slot _ h.symm).symm,C.near_slot _ h⟩

end Chart


end Virial.RandomMatching.Inverse.Lift
