import Virial.ImageGrid

/-! A stored triple has fields x, y, r from left to right, with
18 decimal places per field. The equality check is on decoded boxes. -/
namespace Virial.Grid

def unpack (v : ℕ) : Box := ⟨⟨(v/Q^2 : ℕ), (v/Q%Q : ℕ)⟩, v%Q⟩

def Test.replay (e : Test) : List ℕ → List ℕ → Bool
  | [], [] => true
  | a::l, v::k =>
    decide (e.image a = unpack v) && e.passes a (unpack v) && replay e l k
  | _, _ => false

structure Certified (e : Test) (l k : List ℕ) : Prop where
  ordered : l.map e.image = k.map unpack
  valid : e.check l = true

theorem Test.sound {e : Test} {l k : List ℕ} (h : e.replay l k = true) :
    Certified e l k := by
  induction l generalizing k with
  | nil =>
    cases k with
    | nil => exact ⟨rfl,rfl⟩
    | cons => simp [replay] at h
  | cons a l ih =>
    cases k with
    | nil => simp [replay] at h
    | cons v k =>
      simp only [replay, Bool.and_eq_true, decide_eq_true_eq] at h
      have ht := ih h.2
      constructor
      · rw [List.map_cons, List.map_cons, h.1.1, ht.ordered]
      have hv := ht.valid
      simp only [check, List.all_cons, Bool.and_eq_true] at hv ⊢
      exact ⟨by rw [accept, h.1.1]; exact h.1.2, hv⟩

theorem Certified.append {e : Test} {a b c d : List ℕ}
    (h : Certified e a b) (g : Certified e c d) : Certified e (a++c) (b++d) := by
  constructor
  · rw [List.map_append, List.map_append, h.ordered, g.ordered]
  simp only [Test.check, List.all_append, Bool.and_eq_true]
  exact ⟨h.valid,g.valid⟩

end Virial.Grid
