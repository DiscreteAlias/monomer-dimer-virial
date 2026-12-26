import Virial.ReturnPorts
import Virial.ReturnResidual

/-!
# Which residual disks occur at a first return?

In the split calculation the only passage that can use just one half
is a direct departure from the root. The radius-only calculation uses
the degree bound on every grandchild count.
-/
noncomputable section
namespace Virial.FirstReturn
open Crystal Spectral

structure Model where
  z : ℂ
  G : ℂ
  h : ℂ
  v : ℕ → ℂ
  α : ℂ
  β : ℂ
  split : Bool

def Model.round (M : Model) (d : Disk) : Disk :=
  if M.split then d else (0, size d)

def Model.miss (M : Model) := M.round (missing M.z M.h)

def Model.cost (M : Model) (k T : ℕ) := M.round (present M.z M.h M.α M.β k T)

/-- true denotes the exceptional immediate departure. -/
def Model.allowed (M : Model) (n : ℕ) (ex : Bool) (k T : ℕ) : Prop :=
  if M.split then
    (k < n ∧ T = n-1) ∨ (ex = true ∧
      ((k = n-1 ∧ T = n) ∨ (k = n ∧ T = n-1)))
  else k ≤ n ∧ T = n

def Model.cases (M : Model) (n : ℕ) (ex : Bool) (d : Disk) : Prop :=
  d = M.miss ∨ ∃ k T, M.allowed n ex k T ∧ d = M.cost k T

variable {X : Type*} [DecidableEq X] {n : ℕ} (M : Model)
  {w : Wiring X n} {r : Port X n} {l : List (Port X n)} {c : Center X} {i : Color n}

def cap (n k : ℕ) := if k < n then n-1 else n

def ticket (M : Model) (r : Port X n) (l : List (Port X n)) (x : Port X n) : Disk :=
  if x ∈ seen r l then M.miss else
    M.cost (free r l (ctr x) (!(label x).1)).card
      (if M.split then cap n (free r l (ctr x) (label x).1).card else n)

theorem ticket_away {x y : Port X n} (hx : ctr x ≠ ctr y) (r : Port X n)
    (l : List (Port X n)) : ticket M r (x::l) y = ticket M r l y := by
  have hn : y ≠ x := fun he => hx (congrArg ctr he.symm)
  simp only [ticket, seen_step, Finset.mem_insert, hn, false_or, free_away hx]

def Passage (r : Port X n) (l : List (Port X n)) (c : Center X) (ex : Bool) : Prop :=
  if ex then l = [] ∧ c = ctr r else ∀ b, (free r l c b).card < n

theorem passage_internal (ht : tip r l = site c i)
    (j : Color n) (hj : j.1 = !i.1) :
    Passage r (site c j::l) c false := by
  simp only [Passage, Bool.false_eq_true, if_false]
  intro b
  have ht' : site c i ∈ seen r (site c j::l) := by
    rw [seen_step, ← ht]
    exact Finset.mem_insert_of_mem (tip_mem r l)
  have hj' : site c j ∈ seen r (site c j::l) := by rw [seen_step]; simp
  by_cases he : b = i.1
  · rw [he]; exact free_lt ht'
  · have hb : b = j.1 := by rw [hj]; cases b <;> cases hi : i.1 <;> simp_all
    rw [hb]; exact free_lt hj'

theorem ticket_cases {ex : Bool} (hp : Passage r l c ex) (i : Color n) :
    M.cases n ex (ticket M r l (site c i)) := by
  unfold ticket
  split
  · exact Or.inl rfl
  next hn =>
    refine Or.inr ⟨_, _, ?_, rfl⟩
    simp only [Model.allowed, ctr_site, label_site]
    cases hs : M.split
    · simp [free_le]
    simp only [if_true]
    cases ex
    · change ∀ b, (free r l c b).card < n at hp
      exact Or.inl ⟨hp _, if_pos (hp _)⟩
    · change l = [] ∧ c = ctr r at hp
      obtain ⟨rfl, rfl⟩ := hp
      have hh (b : Bool) : free r [] (ctr r) b = (half n b).erase (label r) := by
        ext j
        have he : site (ctr r) j = r ↔ j = label r :=
          ⟨fun h => congrArg label h, fun h => by rw [h, site_ctr]⟩
        simp [seen, he, and_comm]
      have hpos := i.2.isLt
      right
      refine ⟨rfl, ?_⟩
      rw [hh, hh]
      by_cases h : (label r).1 = i.1
      · have h' : label r ∉ half n (!i.1) := by simp [h]
        rw [Finset.erase_eq_of_notMem h', Finset.card_erase_of_mem (mem_half.mpr h),
          card_half, card_half, cap, if_pos (by omega)]
        exact Or.inr ⟨rfl,rfl⟩
      · have h' : label r ∈ half n (!i.1) := by
          apply mem_half.mpr
          cases a : (label r).1 <;> cases b : i.1 <;> simp_all
        rw [Finset.card_erase_of_mem h', Finset.erase_eq_of_notMem (mt mem_half.mp h),
          card_half, card_half, cap, if_neg (lt_irrefl _)]
        exact Or.inl ⟨rfl,rfl⟩

theorem degree_bound (w : Wiring X n) (r : Port X n) (l : List (Port X n)) :
    (children w.graph r l).card ≤ n+1 := by
  cases l with
  | nil => rw [children_root, SimpleGraph.card_neighborFinset_eq_degree, w.regular.degree_eq]
  | cons x l => exact (children_le w.regular r x l).trans (Nat.le_succ _)

/-- Each child has lost the new arrival itself from the original free
half. Its bridge, if present, restores at most one possibility. -/
theorem grandchild_bound (hv : Valid w.graph r (site c i::l))
    (hm : w.mate (site c i) ∈ seen r l)
    (x : Port X n) (hx : x ∈ children w.graph r (site c i::l)) :
    (children w.graph r (x::site c i::l)).card ≤
      if M.split then cap n (free r l c i.1).card else n := by
  have hdeg := children_le w.regular r x (site c i::l)
  split
  · unfold cap
    split
    · have hxv := mem_children.mp hx
      rw [entered hv (i:=i) rfl (by rw [seen_step]; exact Finset.mem_insert_of_mem hm),
        free_other] at hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      have hj' := (mem_free.mp hj).1
      rw [Valid] at hv
      have hi : i ∈ free r l c i.1 := mem_free.mpr ⟨rfl, hv.2.2⟩
      rw [children_eq hxv (c:=c) (i:=j) rfl, free_other, hj', Bool.not_not, free_take]
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_image_of_injective _ (site_inj _), Finset.card_erase_of_mem hi]
      have hpos := Finset.card_pos.mpr ⟨_,hi⟩
      split <;> simp only [Finset.card_empty, Finset.card_singleton] <;> omega
    · exact hdeg
  · exact hdeg

end Virial.FirstReturn
