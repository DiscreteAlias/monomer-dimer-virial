import Virial.ReturnBounds
import Virial.WordTruncation

/-! Evaluating the local maxima and defining the exact scalar majorants. -/
noncomputable section
namespace Virial.FirstReturn
open Crystal

variable {X : Type*} [DecidableEq X] {n : ℕ} {M : Model} {w : Wiring X n}
  {a : Disk → ℝ}

/-- Supremum over starting oriented edges and finite word lengths. -/
def Model.W (M : Model) (w : Wiring X n) (a : Disk → ℝ) : ℝ :=
  sSup (Set.range fun p : Port X n × ℕ => words w (M.turns n) a p.1 p.2 p.1)

theorem Row.exact_bound (ha : Row M n a) (hr : M.ratio n < 1) (w : Wiring X n) :
    WordBound M w a (M.W w a) := by
  intro x k
  apply le_csSup _ (Set.mem_range_self (f:=fun p : Port X n × ℕ =>
    words w (M.turns n) a p.1 p.2 p.1) (x,k))
  refine ⟨1/(1-M.ratio n), ?_⟩
  rintro _ ⟨p,rfl⟩
  exact ha.total hr _ _ _ _

theorem WordBound.nonneg {B : ℝ} (h : WordBound M w a B) (x : Port X n) : 0 ≤ B := by
  simpa [words] using h x 0

theorem WordBound.upper {B : ℝ} (h : WordBound M w a B) (x : Port X n) : M.W w a ≤ B := by
  apply csSup_le
  · exact ⟨_, Set.mem_range_self (x,0)⟩
  · rintro _ ⟨⟨y,k⟩,rfl⟩
    exact h y k

/-- The possible branch sizes in the two examples are handled
uniformly by taking the maximum over k = 0,...,n and the missing child. -/
def Model.coarseMax (M : Model) (n : ℕ) :=
  max 0 (max (size (missing M.z M.h))
    (Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (n+1) =>
      size (present M.z M.h M.α M.β k.val n))))

theorem coarse_max (M : Model) (n : ℕ) : Coarse M n (M.coarseMax n) := by
  unfold Model.coarseMax
  refine ⟨le_max_of_le_right (le_max_left _ _), ?_⟩
  intro k hk
  apply le_max_of_le_right
  apply le_max_of_le_right
  exact Finset.le_sup' (fun j : Fin (n+1) => size (present M.z M.h M.α M.β j.val n))
    (Finset.mem_univ (⟨k,by omega⟩ : Fin (n+1)))

def Model.ordinary (M : Model) (a : Disk → ℝ) :=
  max 0 (max (a M.miss)
    (max (a (M.cost 0 2)) (max (a (M.cost 1 2)) (a (M.cost 2 2)))))

def Model.allMax (M : Model) (a : Disk → ℝ) :=
  max (M.ordinary a) (max (a (M.cost 2 3)) (a (M.cost 3 2)))

theorem ordinary_nn (M : Model) (a : Disk → ℝ) : 0 ≤ M.ordinary a := le_max_left _ _

theorem all_nn (M : Model) (a : Disk → ℝ) : 0 ≤ M.allMax a :=
  le_max_of_le_left (ordinary_nn M a)

theorem sharp_max (hs : M.split = true) :
    Sharp M (M.allMax phase) (M.ordinary mass) (M.allMax mass) := by
  intro ex d hd
  have hh (a : Disk → ℝ) : a d ≤ if ex then M.allMax a else M.ordinary a := by
    have ho : M.ordinary a ≤ if ex then M.allMax a else M.ordinary a := by
      split
      · exact le_max_left _ _
      exact le_rfl
    rcases hd with rfl|⟨k,T,hk,rfl⟩
    · exact (le_max_of_le_right (le_max_left _ _)).trans ho
    · simp only [Model.allowed, hs, if_true] at hk
      rcases hk with ⟨hk,rfl⟩|⟨he,hk⟩
      · apply le_trans _ ho
        unfold Model.ordinary
        apply le_max_of_le_right
        apply le_max_of_le_right
        have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases this with rfl|rfl|rfl
        · exact le_max_left _ _
        · exact le_max_of_le_right (le_max_left _ _)
        · exact le_max_of_le_right (le_max_right _ _)
      · rw [if_pos he, Model.allMax]
        apply le_max_of_le_right
        rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact le_max_left _ _
        · exact le_max_right _ _
  refine ⟨(hh phase).trans ?_,hh mass⟩
  split
  · exact le_rfl
  exact le_max_left _ _

end Virial.FirstReturn
