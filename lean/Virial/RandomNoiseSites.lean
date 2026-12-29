import Virial.RandomNoiseVariance
import Virial.RandomNoiseTurns

/-! Each original edge type is present at most once per row. Both endpoints
can be handled by pulling the mask back along a bijection. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r d : ℕ} {u : Stub n r → Fin d}

def separated (u : Stub n r → Fin d) :=
  ∀ x y, x.1 = y.1 → u x = u y → x = y

def group (u : Stub n r → Fin d) (i : Fin d) :=
  univ.filter fun x => u x = i

def jointGroup (u : Stub n r → Fin d) (i j : Fin d) :=
  univ.filter fun x : Turn n r => u (enter x) = i ∧ u (leave x) = j

def markedPort (σ : Pairing n r) (x : Stub n r) : EdgeSet n r := {σ x}
def markedTurn (σ : Pairing n r) (x : Turn n r) : EdgeSet n r :=
  {σ (enter x), σ (leave x)}

theorem isolated {I : Type} {s : Finset I} {f : I → Fin n} {U : I → EdgeSet n r}
    (hf : Set.InjOn f s) (hn : 0 < n) (hu : ∀ i ∈ s, (U i).card ≤ 2)
    (h : ∀ i j, ¬Disjoint (U i) (U j) → f i = f j) :
    LocalFamily s U 1 := by
  constructor
  · rw [one_mul]
    have ht := card_le_univ (s.image f)
    rw [card_image_of_injOn hf,Fintype.card_fin] at ht
    exact_mod_cast ht
  · exact hu
  intro i hi
  have ht : (s.filter fun j => ¬Disjoint (U i) (U j)) ⊆ {i} := by
    intro j hj
    obtain ⟨hj,hx⟩ := mem_filter.mp hj
    rw [mem_singleton]
    exact hf hj hi (h _ _ hx).symm
  exact_mod_cast (card_le_card ht).trans_eq (card_singleton i)

theorem site_family (ht : separated u) (hn : 0 < n) (σ : Pairing n r) (i : Fin d) :
    LocalFamily (group u i) (markedPort σ) 1 := by
  refine isolated (f := Prod.fst) ?inj hn ?size ?contact
  case size => intro x _; simp [markedPort]
  case contact =>
    intro x y h
    have he : x = y := by simpa [markedPort] using h
    rw [he]
  case inj =>
    intro x hx y hy he
    exact ht x y he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem turn_family (ht : separated u) (hn : 0 < n) (σ : Pairing n r) (i j : Fin d) :
    LocalFamily (jointGroup u i j) (markedTurn σ) 1 := by
  refine isolated (f := Prod.fst) ?inj hn ?size ?contact
  case size =>
    intro x _
    simp [markedTurn,enter_ne x]
  case contact =>
    intro x y h
    obtain ⟨z,hz,hw⟩ := not_disjoint_iff.mp h
    simp only [markedTurn,mem_insert,mem_singleton] at hz hw
    rcases hz with rfl|rfl <;> rcases hw with e|e <;> exact congrArg (fun z : Stub n r => z.1) (σ.injective e)
  case inj =>
    intro x hx y hy he
    obtain ⟨ha,hb⟩ := (mem_filter.mp hx).2
    obtain ⟨hc,hd⟩ := (mem_filter.mp hy).2
    have h₁ := ht (enter x) (enter y) he (ha.trans hc.symm)
    have h₂ := ht (leave x) (leave y) he (hb.trans hd.symm)
    exact Prod.ext he (Subtype.ext (Prod.ext (congrArg (fun z : Stub n r => z.2) h₁) (congrArg (fun z : Stub n r => z.2) h₂)))

end Virial.RandomMatching.Inverse.Noise
