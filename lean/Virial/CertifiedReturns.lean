import Virial.Estimate
import Virial.LiftMap
import Virial.TableFour
import Virial.TableLift
import Virial.TableFive

/-! Kernel-certified bounds for the actual center graphs. The only
numerical hypotheses concern the two turn weights. -/
noncomputable section
namespace Virial.Certificate
open Crystal FirstReturn Half

def fourBound := estimate 3 8 319256382 sharp fourRows
def liftBound := estimate 3 8 34302222 flat liftRows
def fiveBound := estimate 4 7 231881912 flat fiveRows

theorem certified {X : Type*} [DecidableEq X] {n : ℕ} {w : Wiring X n}
    {c : Code n} [NeZero c.slots] (g : Good c) (p : Covers w c) (d : Color n)
    (m : Mode) (hm : m = sharp ∨ m = flat) (l : ℕ)
    (h : c.letters.length^(2*(l+1)-1) < radix) (hl : 2*(l+1) ≤ 16)
    (hk : 1 < degree n) {rows : List (List ℕ)} {C : ℕ}
    (ht : (List.range (l+1)).map (fun j => row c m d (j+1)) = rows)
    (hc : collision c d (l+1) = C)
    {M : Model} {a : Disk → ℝ} {o s : ℝ}
    (ha : Gauge (n:=n) (M.turns n) a)
    (ho : a (M.turns n).1 ≤ o) (hs : a (M.turns n).2 ≤ s)
    (hsub : (degree n-1)*max o s < 1) :
    WordBound M w a (estimate n (l+1) C m rows o s) := by
  apply polynomial_test ha ho hs (!m.seam)
  intro x k
  have hu := estimate_bound g p (ctr x) (label x) d m hm l h hl hk
    (ha.pos.1.trans ho) (ha.pos.2.trans hs) hsub k
  rw [hc, ht, site_ctr] at hu
  exact hu

theorem degree_eq (n : ℕ) : degree n = 2 * n := by
  simp [degree, Color, Fintype.card_prod]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
  {M : Model} {a : Disk → ℝ} {o s : ℝ}

open scoped Classical in
theorem four_words {q : Color 3 → E} (hq : Gram q)
    (ha : Gauge (n:=3) (M.turns 3) a)
    (ho : a (M.turns 3).1 ≤ o) (hs : a (M.turns 3).2 ≤ s)
    (hsub : 5 * max o s < 1) : WordBound M (wiring q) a (fourBound o s) :=
  certified four_good (four_map hq) (base 3) sharp (Or.inl rfl) 7
    (by decide) (by decide) (by norm_num [degree_eq]) four_table four_collision
    ha ho hs (by norm_num [degree_eq]; exact hsub)

theorem lift_words (ha : Gauge (n:=3) (M.turns 3) a)
    (ho : a (M.turns 3).1 ≤ o) (hs : a (M.turns 3).2 ≤ s)
    (hsub : 5 * max o s < 1) : WordBound M Hex.wiring a (liftBound o s) :=
  certified lift_good lift_map (base 3) flat (Or.inr rfl) 7
    (by decide) (by decide) (by norm_num [degree_eq]) lift_table lift_collision
    ha ho hs (by norm_num [degree_eq]; exact hsub)

open scoped Classical in
theorem five_words {q : Color 4 → E} (hq : Gram q)
    (ha : Gauge (n:=4) (M.turns 4) a)
    (ho : a (M.turns 4).1 ≤ o) (hs : a (M.turns 4).2 ≤ s)
    (hsub : 7 * max o s < 1) : WordBound M (wiring q) a (fiveBound o s) :=
  certified five_good (five_map hq) (base 4) flat (Or.inr rfl) 6
    (by decide) (by decide) (by norm_num [degree_eq]) five_table five_collision
    ha ho hs (by norm_num [degree_eq]; exact hsub)

end Virial.Certificate
