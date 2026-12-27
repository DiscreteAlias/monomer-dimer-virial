import Virial.LiftChildren
import Virial.ImagePath

/-! Replace selected lift intervals by their two children, leaving the
original certificate intact. Check the complete new partition, including
the junction with the unchanged access piece. -/
namespace Virial.Grid

def splice {α : Type} : List α → ℕ → List α → List α
  | [], _, _ => []
  | x::xs, m, ys =>
    if m%2 = 0 then x :: splice xs (m/2) ys
    else ys.take 2 ++ splice xs (m/2) (ys.drop 2)

theorem splice_mem {α : Type} {xs ys : List α} {m : ℕ} {x : α}
    (h : x ∈ splice xs m ys) : x ∈ xs ∨ x ∈ ys := by
  induction xs generalizing m ys with
  | nil => simp [splice] at h
  | cons a xs ih =>
    rw [splice] at h
    split at h
    · rcases List.mem_cons.mp h with rfl|hr
      · exact Or.inl (by simp)
      exact (ih hr).imp_left (List.mem_cons_of_mem _)
    have hh : x ∈ ys.take 2 ∨ x ∈ ys.drop 2 → x ∈ ys := by
      intro ht
      rw [← List.take_append_drop 2 ys]
      exact List.mem_append.mpr ht
    rcases List.mem_append.mp h with hl|hr
    · exact Or.inr (hh (Or.inl hl))
    rcases ih hr with hl|hd
    · exact Or.inl (List.mem_cons_of_mem _ hl)
    exact Or.inr (hh (Or.inr hd))

theorem splice_map {α β : Type} (f : α → β) (xs : List α) (m : ℕ) (ys : List α) :
    (splice xs m ys).map f = splice (xs.map f) m (ys.map f) := by
  induction xs generalizing m ys with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : m%2 = 0
    · simp [splice, h, ih]
    simp [splice, h, ih, List.map_take, List.map_drop]

theorem Certified.splice_ok {e : Test} {a b c d : List ℕ}
    (h : Certified e a b) (g : Certified e c d) (m : ℕ) :
    Certified e (splice a m c) (splice b m d) := by
  constructor
  · rw [splice_map, splice_map, h.ordered, g.ordered]
  apply List.all_eq_true.mpr
  intro x hx
  rcases splice_mem hx with hl|hr
  · exact List.all_eq_true.mp h.valid x hl
  exact List.all_eq_true.mp g.valid x hr

namespace Records
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000

def refinedRows := splice liftRows liftMask liftChildren
def refinedImages := splice liftImages liftMask liftChildImages

theorem refined_ok : Certified liftTest refinedRows refinedImages :=
  liftImages_ok.splice_ok liftChildImages_ok liftMask

theorem refined_length : refinedRows.length = 783 := by decide +kernel

theorem refined_chain : chain 3 liftCurve 0 refinedRows = true := by decide +kernel

end Records

open Crystal Spectral MeasureTheory

open scoped Classical in
theorem refined_image {r : Port Hex.Index 3} {a : ℕ} {z : ℂ}
    {A : TreeSpace (Port Hex.Index 3) →L[ℂ] TreeSpace (Port Hex.Index 3)} {μ : Measure ℝ}
    (law : RootLaw Hex.wiring.graph r 3 A μ)
    (ha : a ∈ Records.refinedRows) (hz : (decode 3 a).domain.has z) :
    (liftImage a).has (g A z) := by
  rcases splice_mem ha with hl|hr
  · exact lift_image law hl hz
  exact lift_checked law (row_checked Records.liftChildren_ok hr) hz

end Virial.Grid
