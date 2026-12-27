import Virial.Decode
import Virial.Projection
import Virial.HalfJoin

/-! A fixed first color can be sent to each color separately. Summing
these inequalities over destination colors pays for the degree factor
in the middle row sum, even if the quotient loses edge transitivity. -/
noncomputable section
namespace Virial.Certificate
open Crystal FirstReturn Half

variable {X : Type*} [DecidableEq X] {n : ℕ} {w : Wiring X n}
  {c : Code n} [NeZero c.slots] (g : Good c) (p : Covers w c)
  (z : Center X) (a d : Color n) {o s : ℝ}

omit [NeZero c.slots] in
include p in
theorem project_paths (m : Mode) (ho : 0 ≤ o) (hs : 0 ≤ s) (r : ℕ) :
    paths (cross w) z m a o s r z a ≤ paths (jump c) (source c) m d o s r (source c) d := by
  obtain ⟨f,σ,hz,hd,hf,hp⟩ := p z a d
  have h := paths_map (cross w) z m a ho hs (jump c) f σ hf hp r z a
  rwa [hz, hd] at h

include g in
theorem square_value (b : ℕ) (h : c.letters.length^(2*(b+1)-1) < radix) :
    (∑ x, (K (jump c) b (source c) x)^2) = (collision c d (b+1) : ℝ) := by
  rw [← squares (jump c) (source c) d g.back, collision, g.sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa [source] using g.uniform (square (b+1)) rfl d _ (source c) i h

omit [NeZero c.slots] in
include p in
theorem divide_degree (r : ℕ) :
    degree n * paths (cross w) z flat a 1 1 r z a ≤
      D (jump c) r (point (source c)) (source c) := by
  have h (i : Color n) := project_paths p z a i flat zero_le_one zero_le_one r
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (h i).trans_eq
    (closed (jump c) (source c) i r (source c) i))
  simpa [degree, D] using ht

def remainder (n h C : ℕ) (b : ℝ) : ℝ :=
  C * b^(2*h-1) * (degree n-1) * b^2 / (1 - ((degree n-1)*b)^2)

def count (w : Wiring X n) (z : Center X) (a : Color n) (h j : ℕ) :=
  paths (cross w) z flat a 1 1 (2*h+(2*j+1)) z a

include p g in
theorem all_later (l : ℕ) (h : c.letters.length^(2*(l+1)-1) < radix)
    (hk : 1 < degree n) {b : ℝ} (hb : 0 ≤ b) (hsub : (degree n-1)*b < 1) :
    Summable (fun j => count w z a (l+1) j * b^(2*(l+1)-1) * b^(2*j+2)) ∧
    (∑' j, count w z a (l+1) j * b^(2*(l+1)-1) * b^(2*j+2)) ≤
      remainder n (l+1) (collision c d (l+1)) b := by
  have ht := ReturnTail.return_tail (K (jump c) l (source c))
    (fun j => K (jump c) (2*j+1)) (count w z a (l+1))
    hk hb (pow_nonneg hb (2*(l+1)-1)) hsub
    (fun j x y => D_nn (jump c) (point_nn y) _ x)
    (fun j => K_symm (jump c) g.back _)
    (fun j x => (K_row (jump c) g.back _ x).le)
    (fun j => paths_nn (cross w) z flat a zero_le_one zero_le_one _ z a)
    (fun j => (divide_degree p z a _).trans (middle (jump c) (source c) g.back l (2*j+1)))
  rw [square_value g d l h] at ht
  exact ht

def score (m : Mode) (xs : List ℕ) (r : ℕ) (o s : ℝ) : ℝ :=
  if m.split then evaluate (fun j => xs[j]?.getD 0) r o s
  else (xs[0]?.getD 0 : ℕ) * (max o s)^r

include p g in
theorem short_bound (m : Mode) (hm : m = sharp ∨ m = flat) (ho : 0 ≤ o) (hs : 0 ≤ s)
    (j : ℕ) (h : c.letters.length^(2*j+1) < radix) (hr : 2*j+1 < 16) :
    paths (cross w) z m a o s (2*j+1) z a ≤
      score m (row c m d (j+1)) (2*j+1) o s := by
  have he : 2*(j+1)-1 = 2*j+1 := by omega
  rcases hm with rfl | rfl
  · refine (project_paths p z a d sharp ho hs _).trans
      ((g.weighted ho hs d _ (source c) d h hr).trans_eq ?_)
    change _ = evaluate _ _ _ _
    unfold evaluate
    apply Finset.sum_congr rfl
    intro t ht
    have ht' : t < 2*(j+1) := by have := Finset.mem_range.mp ht; omega
    have get : (List.range (2*(j+1)))[t]? = some t := by
      rw [List.getElem?_eq_getElem (by simpa using ht'), List.getElem_range]
    simp [row, he, sharp, segment, source, List.getElem?_map, get]
  · refine (paths_max (cross w) z flat a ho hs rfl _ _ _).trans ?_
    have hu := (project_paths p z a d flat zero_le_one zero_le_one _).trans_eq
      (g.uniform flat rfl d _ (source c) d h)
    apply (mul_le_mul_of_nonneg_right hu (pow_nonneg (le_max_of_le_left ho) _)).trans_eq
    simp [score, row, flat, source, he]

end Virial.Certificate
