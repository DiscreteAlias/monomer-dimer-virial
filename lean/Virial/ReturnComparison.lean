import Virial.ReturnWords
import Virial.ReturnCases

/-!
# From a grouped first hit to nonnegative word sums

Only the scalar word majorant may ignore collisions with earlier centers.
The first and last colors of an actual first repeat are distinct.
-/
noncomputable section
namespace Virial.FirstReturn
open Crystal

variable {X : Type*} [DecidableEq X] {n : ℕ} {w : Wiring X n} {t : Disk × Disk}

def phase (d : Disk) := ‖d.1‖
def mass (d : Disk) := d.2

structure Gauge {n : ℕ} (t : Disk × Disk) (a : Disk → ℝ) : Prop where
  zero : a 0 = 0
  pos : 0 ≤ a t.1 ∧ 0 ≤ a t.2
  subadd : ∀ (s : Finset (Color n)) (d : Color n → Disk) (i : Color n),
    a (∑ j ∈ s, turn t i j * d j) ≤ ∑ j ∈ s, a (turn t i j) * a (d j)

theorem gauge_phase (t : Disk × Disk) : Gauge (n:=n) t phase := by
  refine ⟨norm_zero, ⟨norm_nonneg _, norm_nonneg _⟩, fun s d i => ?_⟩
  simp only [phase, Prod.fst_sum, Prod.fst_mul, ← norm_mul]
  exact norm_sum_le _ _

theorem gauge_mass (ht : Nonneg t) : Gauge (n:=n) t mass := by
  refine ⟨rfl, ht, fun s d i => ?_⟩
  simp only [mass, Prod.snd_sum, Prod.snd_mul, le_refl]

variable {a : Disk → ℝ}

theorem Gauge.nn (ha : Gauge (n:=n) t a) (i j : Color n) :
    0 ≤ a (turn t i j) := by unfold turn; split; exact ha.pos.2; exact ha.pos.1

theorem words_nn (ha : Gauge (n:=n) t a) (w : Wiring X n) (start : Port X n)
    (m : ℕ) (x : Port X n) : 0 ≤ words w t a start m x := by
  induction m generalizing x with
  | zero => simp [words]
  | succ m ih =>
    rw [words]
    exact add_nonneg (by split <;> simp)
      (Finset.sum_nonneg fun j _ => mul_nonneg (ha.nn _ j) (ih _))

theorem compare (ha : Gauge (n:=n) t a) {B : ℝ} (hB : 0 ≤ B)
    (start : Port X n) (D : Port X n → Disk) (hd : ∀ y, ctr y = ctr start → a (D y) ≤ B)
    (m : ℕ) (S : Finset (Center X)) (x : Port X n)
    (hs : x = start ∨ ctr (w.mate start) ∈ S) (hne : w.mate x ≠ start) :
    a (hit w t m S (onlyAt (ctr start) D) x) ≤ words w t a start m x * B := by
  induction m generalizing S x with
  | zero => simp [hit, words, ha.zero]
  | succ m ih =>
    let y := w.mate x
    simp only [hit, words, add_mul]
    have hsum : 0 ≤ (∑ j ∈ Finset.univ.erase (label y),
        a (turn t (label y) j) * words w t a start m (site (ctr y) j)) * B :=
      mul_nonneg (Finset.sum_nonneg fun j _ =>
        mul_nonneg (ha.nn _ j) (words_nn ha _ _ _ _)) hB
    by_cases hy : ctr (w.mate x) ∈ S
    · rw [if_pos hy]
      refine le_add_of_le_of_nonneg ?_ hsum
      unfold onlyAt
      by_cases he : ctr (w.mate x) = ctr start
      · rw [if_pos he, if_pos (And.intro he hne), one_mul]; exact hd _ he
      · simp [he, ha.zero]
    · rw [if_neg hy]
      refine le_add_of_nonneg_of_le (mul_nonneg (by split <;> simp) hB) ?_
      unfold gather
      apply (ha.subadd _ _ _).trans
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (ha.nn _ j)
      apply ih
      · right
        rcases hs with rfl|hs
        · exact Finset.mem_insert_self _ _
        exact Finset.mem_insert_of_mem hs
      · intro he
        have he' := congrArg w.mate he
        rw [w.twice] at he'
        rcases hs with rfl|hs
        · exact (Finset.mem_erase.mp hj).1 (congrArg label he')
        rw [← he'] at hs
        exact hy hs

def Model.turns (M : Model) (n : ℕ) := weights n M.h M.v

/-- B bounds one fixed departure, uniformly in its prefix. -/
def Allowance (M : Model) (w : Wiring X n) (ex : Bool) (B : ℝ) : Prop :=
  ∀ (x : Port X n) (m : ℕ) (S : Finset (Center X)) (D : Port X n → Disk),
    (∀ y, ctr y = ctr x → M.cases n ex (D y)) →
    size (hit w (M.turns n) m (insert (ctr x) S) (onlyAt (ctr x) D) x) ≤ B

def WordBound (M : Model) (w : Wiring X n) (a : Disk → ℝ) (W : ℝ) :=
  ∀ (x : Port X n) (m : ℕ), words w (M.turns n) a x m x ≤ W

theorem allowance {M : Model} {ex : Bool} {C V P W : ℝ}
    (hc : 0 ≤ C) (hv : 0 ≤ V)
    (hd : ∀ d, M.cases n ex d → phase d ≤ C ∧ mass d ≤ V)
    (hp : WordBound M w phase P) (hw : WordBound M w mass W) :
    Allowance M w ex (P*C + W*V) := by
  intro x m S D hh
  have hn : w.mate x ≠ x := fun he => mate_ne w x (congrArg ctr he)
  have ht : Nonneg (M.turns n) := weight_nonneg _ _ _
  exact add_le_add
    ((compare (gauge_phase (M.turns n)) hc x D (fun y he => (hd _ (hh y he)).1)
      m (insert (ctr x) S) x (Or.inl rfl) hn).trans (mul_le_mul_of_nonneg_right (hp x m) hc))
    ((compare (gauge_mass ht) hv x D (fun y he => (hd _ (hh y he)).2)
      m (insert (ctr x) S) x (Or.inl rfl) hn).trans (mul_le_mul_of_nonneg_right (hw x m) hv))

end Virial.FirstReturn
