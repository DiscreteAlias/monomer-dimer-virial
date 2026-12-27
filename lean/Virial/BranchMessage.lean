import Virial.Branches
import Virial.Cavity
import Virial.Matching

/-!
# Quotient vacancy messages on a simple path tree

Delete the images of the ancestors of the current tip. Injectivity on a
sufficiently large metric ball identifies the children of every short branch
with the remaining neighbors in the quotient. Thus the finite matching
deletion identity gives the message equation up to the specified depth.
-/

noncomputable section
namespace Virial.Spectral

variable {V W E : Type*} [DecidableEq V] [DecidableEq W] [Fintype W] [MetricSpace E]

/-- The vertices left before the next deletion. The implicit root has no ancestors. -/
private def remaining (r : V) (φ : V → W) : List V → Finset W
  | [] => Finset.univ
  | _ :: l => Finset.univ \ (seen r l).image φ

private lemma remaining_cons (r : V) (φ : V → W) (x : V) (l : List V) :
    remaining r φ (x :: l) = (remaining r φ l).erase (φ (tip r l)) := by
  cases l with
  | nil =>
    ext y
    simp [remaining, tip, seen]
  | cons z l =>
    have hs : seen r (z :: l) = insert z (seen r l) := by
      rw [seen, seen, List.toFinset_cons, Finset.insert_comm]
    ext y
    simp [remaining, tip, hs]

variable {G : SimpleGraph V} {p : V → E}

/-- Local injectivity prevents a short simple path from deleting its own tip. -/
private lemma remaining_tip (hu : ∀ x y, G.Adj x y → dist (p x) (p y) = 1)
    {m : ℕ} (φ : V → W)
    (hinj : ∀ x y, dist (p x) (p y) ≤ (m : ℝ) + 2 → φ x = φ y → x = y)
    {r : V} {l : List V} (hv : Valid G r l) (hl : l.length ≤ m + 1) :
    φ (tip r l) ∈ remaining r φ l := by
  cases l with
  | nil => exact Finset.mem_univ _
  | cons x l =>
    rw [Valid] at hv
    have hlen : (l.length : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.le_of_succ_le_succ hl)
    change φ x ∈ Finset.univ \ (seen r l).image φ
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hh
    obtain ⟨u, hs, he⟩ := Finset.mem_image.mp hh
    have hd : dist (p u) (p x) ≤ (m : ℝ) + 2 := by
      refine (dist_triangle _ (p (tip r l)) _).trans ?_
      rw [dist_comm (p u) (p (tip r l)), hu _ _ hv.2.1]
      exact add_le_add ((hv.1.distance hu hs).trans hlen) (by norm_num)
    exact hv.2.2 (hinj u x hd he ▸ hs)

variable [G.LocallyFinite] {H : SimpleGraph W} [H.LocallyFinite]

/-- Lift finite-volume vacancies to bounded messages on the whole tree. Only
levels zero through `m` of the recurrence require local injectivity. -/
theorem quotient_message (hu : ∀ x y, G.Adj x y → dist (p x) (p y) = 1) (r : V)
    {m : ℕ} (φ : V → W) (he : ∀ x y, H.Adj (φ x) y ↔ ∃ u, φ u = y ∧ G.Adj x u)
    (hinj : ∀ x y, dist (p x) (p y) ≤ (m : ℝ) + 2 → φ x = φ y → x = y)
    {t : ℝ} (ht : 0 < t) :
    ∃ R, Message (children G r) t R m ∧
      R [] = Dimer.vacancy H Finset.univ (φ r) t := by
  classical
  let R : List V → ℝ := fun l =>
    if Valid G r l ∧ φ (tip r l) ∈ remaining r φ l then
      Dimer.vacancy H (remaining r φ l) (φ (tip r l)) t
    else 1
  have hR {l : List V} (hv : Valid G r l) (ha : φ (tip r l) ∈ remaining r φ l) :
      R l = Dimer.vacancy H (remaining r φ l) (φ (tip r l)) t := if_pos ⟨hv, ha⟩
  refine ⟨R, ⟨?_, ?_⟩, ?_⟩
  · intro l
    dsimp only [R]
    split
    · rename_i h
      exact Dimer.vacancy_bounds H _ _ h.2 ht.le
    · exact ⟨zero_lt_one, le_rfl⟩
  · intro l hl
    by_cases hv : Valid G r l
    · have ha := remaining_tip hu φ hinj hv (hl.trans (Nat.le_succ _))
      have hchild (x : V) (hx : x ∈ children G r l) :
          φ x ∈ remaining r φ (x :: l) :=
        remaining_tip hu φ hinj (mem_children.mp hx) (Nat.succ_le_succ hl)
      have hadj (x : V) (hx : x ∈ children G r l) : G.Adj (tip r l) x := by
        rw [mem_children, Valid] at hx
        exact hx.2.1
      have hsum : (∑ x ∈ children G r l, R (x :: l)) =
          ∑ y ∈ (H.neighborFinset (φ (tip r l))).filter (fun y => y ∈ remaining r φ l),
            Dimer.vacancy H ((remaining r φ l).erase (φ (tip r l))) y t := by
        refine Finset.sum_bij (fun x _ => φ x) ?_ ?_ ?_ ?_
        · intro x hx
          have hm := hchild x hx
          rw [remaining_cons] at hm
          exact Finset.mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr
            ((he _ _).mpr ⟨x, rfl, hadj x hx⟩), (Finset.mem_erase.mp hm).2⟩
        · intro x hx y hy heq
          refine hinj x y ((dist_triangle _ (p (tip r l)) _).trans ?_) heq
          rw [hu _ _ (hadj x hx).symm, hu _ _ (hadj y hy)]
          linarith only [Nat.cast_nonneg (α := ℝ) m]
        · intro y hy
          obtain ⟨hn, hm⟩ := Finset.mem_filter.mp hy
          have ha' := (H.mem_neighborFinset _ _).mp hn
          obtain ⟨x, rfl, hx⟩ := (he _ _).mp ha'
          have hm' : φ x ∈ (remaining r φ l).erase (φ (tip r l)) :=
            Finset.mem_erase.mpr ⟨ha'.ne', hm⟩
          rw [← remaining_cons r φ x, remaining] at hm'
          refine ⟨x, mem_children.mpr ?_, rfl⟩
          rw [Valid]
          exact ⟨hv, hx, fun hs => (Finset.mem_sdiff.mp hm').2
            (Finset.mem_image.mpr ⟨x, hs, rfl⟩)⟩
        · intro x hx
          have hi := hR (mem_children.mp hx) (hchild x hx)
          rw [remaining_cons] at hi
          exact hi
      rw [hR hv ha, Dimer.vacancy_rec H _ _ ha ht.le, hsum]
    · simp [R, children, hv]
  · exact hR (l := []) (by simp [Valid]) (Finset.mem_univ _)

end Virial.Spectral
