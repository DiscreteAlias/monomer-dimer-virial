import Virial.ReturnCosts
import Virial.HexNetwork

/-!
# A finite set of starting edges for each scalar word test

Translation preserves both colors at every turn. We retain both sides,
every initial label and all three phases of the lift. No transitivity
assumption on the weighted nonbacktracking kernel is needed.
-/
noncomputable section
namespace Virial.FirstReturn
open Crystal

variable {X : Type*} [DecidableEq X] {n : ℕ} {t : Disk × Disk} {a : Disk → ℝ}
  {M : Model} {w : Wiring X n}

def move (f : X → X) (x : Port X n) : Port X n := (f x.1, x.2)

theorem words_move (f : X → X) (hf : Function.Injective f)
    (hs : ∀ b i x, w.step b i (f x) = f (w.step b i x))
    (x : Port X n) (m : ℕ) (y : Port X n) :
    words w t a (move f x) m (move f y) = words w t a x m y := by
  induction m generalizing y with
  | zero => simp [words]
  | succ m ih =>
    have he : w.mate (move f y) = move f (w.mate y) := by simp [move, Wiring.mate, hs]
    have hc : ctr (move f (w.mate y)) = ctr (move f x) ↔ ctr (w.mate y) = ctr x := by
      simp [ctr, move, hf.eq_iff]
    have hn : move f (w.mate y) ≠ move f x ↔ w.mate y ≠ x := by
      simp [move, hf.eq_iff, Prod.ext_iff]
    rw [words, words, he]
    simp only [hc, hn, show label (move f (w.mate y)) = label (w.mate y) from rfl]
    congr 1
    exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (ih (site (ctr (w.mate y)) j))

def Model.testAt (M : Model) (w : Wiring X n) (a : Disk → ℝ) (k : ℕ) (x : Port X n) :=
  words w (M.turns n) a x k x + (M.ratio n)^k * (1/(1-M.ratio n))

open scoped Classical in
theorem simplex_test {E : Type*} [NormedAddCommGroup E] [NeZero n] {q : Color n → E}
    (ha : Row M n a) (hr : M.ratio n < 1) (k : ℕ) {W : ℝ}
    (hw : ∀ b i, M.testAt (wiring q) a k (0,b,i) ≤ W) :
    WordBound M (wiring q) a W := by
  apply ha.finite_test hr k
  rintro ⟨x,b,i⟩
  let f : period q → period q := fun y => x+y
  have hs (s : Bool) (j : Color n) (u : period q) :
      (wiring q).step s j (f u) = f ((wiring q).step s j u) := by
    cases s <;> simp [wiring, f, add_assoc, sub_eq_add_neg]
  have hh := words_move (t:=M.turns n) (a:=a) (w:=wiring q) f
    (fun _ _ h => add_left_cancel h) hs (0,b,i) k (0,b,i)
  rw [show move f (0,b,i) = (x,b,i) by simp [move,f]] at hh
  rw [hh]
  exact hw b i

open scoped Classical in
theorem lift_test (ha : Row M 3 a) (hr : M.ratio 3 < 1) (k : ℕ) {W : ℝ}
    (hw : ∀ p b i, M.testAt Hex.wiring a k ((p,0),b,i) ≤ W) :
    WordBound M Hex.wiring a W := by
  apply ha.finite_test hr k
  rintro ⟨⟨p,x⟩,b,i⟩
  let f : Hex.Index → Hex.Index := fun y => (y.1, x+y.2)
  have hf : Function.Injective f := by
    rintro ⟨u,s⟩ ⟨v,t⟩ he
    simp [f] at he
    exact Prod.ext he.1 he.2
  have hs (s : Bool) (j : Color 3) (u : Hex.Index) :
      Hex.wiring.step s j (f u) = f (Hex.wiring.step s j u) := by
    simp [Hex.wiring, f, add_assoc]
  have hh := words_move (t:=M.turns 3) (a:=a) (w:=Hex.wiring) f hf hs
    ((p,0),b,i) k ((p,0),b,i)
  rw [show move f ((p,0),b,i) = ((p,x),b,i) by simp [move,f]] at hh
  rw [hh]
  exact hw p b i

end Virial.FirstReturn
