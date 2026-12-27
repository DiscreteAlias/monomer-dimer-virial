import Virial.ReferenceCheck
import Virial.GridProduct
import Virial.WordTruncation

/-! Accumulate all paths of each parity. For phase, take the norm only
after adding the squared complex paths. -/
namespace Virial.Grid
open FirstReturn Certificate.Fixed

structure Bin where
  phase : Box
  mass : ℕ

def Bin.plus (a b : Bin) : Bin := ⟨a.phase.plus b.phase, a.mass+b.mass⟩
def Bin.term (p : Box) (k : ℕ) : Bin :=
  ⟨(p.product p).times k, k * mul p.upper p.upper⟩

def Sample.path (s : Sample) : ℕ → Box
  | 0 => Box.one
  | j+1 => (path s j).product (s.box (j+2))

def Sample.bins (s : Sample) (n : ℕ) : Bin × Bin :=
  let f (j k : ℕ) := Bin.term (s.path j) k
  if n = 3 then
    (((f 1 3).plus (f 3 12)).plus (f 5 12), (f 2 6).plus (f 4 12))
  else
    ((((f 1 4).plus (f 3 36)).plus (f 5 144)).plus (f 7 144),
      ((f 2 12).plus (f 4 72)).plus (f 6 144))

structure Rates where
  Z : ℕ
  A : ℕ
  P : ℕ
  O : ℕ
  S : ℕ
  U : ℕ
  V : ℕ
  deriving DecidableEq

def charges (n H : ℕ) (a b : Bin) : Rates :=
  let Z := a.mass + b.mass
  let A := mul H Z
  ⟨Z, A, ratio (Q+Z) (Q-A), up (mul H a.mass) n, up (mul H b.mass) (n-1),
    up (mul H a.phase.upper) n, up (mul H b.phase.upper) (n-1)⟩

def Sample.rates (s : Sample) (n : ℕ) : Rates :=
  let H := (s.box 1).upper
  charges n (mul H H) (s.bins n).1 (s.bins n).2

def Bin.covers (a : Bin) (d : Disk) := a.phase.has d.1 ∧ d.2 ≤ val a.mass

theorem Bin.covers.plus {a b : Bin} {d e : Disk} (ha : a.covers d) (hb : b.covers e) :
    (a.plus b).covers (d+e) := by
  refine ⟨ha.1.plus hb.1, ?_⟩
  change d.2 + e.2 ≤ val (a.mass + b.mass)
  rw [add_val]
  exact add_le_add ha.2 hb.2

theorem term_ok {a : Box} {z : ℂ} (h : a.has z) (k : ℕ) :
    (Bin.term a k).covers ((k:Disk) * gain z) := by
  constructor
  · simpa [Bin.term, gain, pow_two] using (h.product h).times k
  simpa [Bin.term, gain, multiple_val] using
    mul_le_mul_of_nonneg_left h.sq (Nat.cast_nonneg (α:=ℝ) k)

variable {s : Sample} {n : ℕ} {M : Model}

theorem Inside.path (h : Inside s n M) (j : ℕ) (hj : j < 2*n) :
    (s.path j).has (partialPath M.v j) := by
  induction j with
  | zero => exact has_one
  | succ j ih =>
    rw [Sample.path, partialPath]
    exact (ih (by omega)).product (h.internal (j+1) (by omega) hj)

theorem Inside.bins (h : Inside s n M) (hn : n = 3 ∨ n = 4) :
    (s.bins n).1.covers ((n:Disk) * (block n M.v).1) ∧
    (s.bins n).2.covers (((n-1:ℕ):Disk) * (block n M.v).2) := by
  have ht (j k : ℕ) (hj : j < 2*n) := term_ok (h.path j hj) k
  rcases hn with rfl | rfl
  · have ho := ((ht 1 3 (by decide)).plus (ht 3 12 (by decide))).plus (ht 5 12 (by decide))
    have he := (ht 2 6 (by decide)).plus (ht 4 12 (by decide))
    norm_num only [block_three, Sample.bins, if_true, Nat.cast_ofNat, Nat.reduceSub]
    constructor
    · convert ho using 1
      norm_num
      ring
    · convert he using 1
      norm_num
      ring
  · have ho := (((ht 1 4 (by decide)).plus (ht 3 36 (by decide))).plus
        (ht 5 144 (by decide))).plus (ht 7 144 (by decide))
    have he := ((ht 2 12 (by decide)).plus (ht 4 72 (by decide))).plus (ht 6 144 (by decide))
    norm_num only [block_four, Sample.bins, if_neg (show (4:ℕ) ≠ 3 by decide),
      Nat.cast_ofNat, Nat.reduceSub]
    constructor
    · convert ho using 1
      norm_num
      ring
    · convert he using 1
      norm_num
      ring

end Virial.Grid
