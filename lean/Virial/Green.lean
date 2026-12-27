import Virial.Pressure
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Root Green functions and the word representation of rooted trees

New letters are prepended, so the empty list is the root. Using all
words as the ambient index set permits a common Hilbert space for all
prefix-closed trees. A missing edge contributes zero.
-/

noncomputable section
open scoped InnerProductSpace

namespace Virial.Spectral

def green {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (e : H) (z : ℂ) : ℂ := ⟪e, (resolvent A z) e⟫_ℂ

abbrev TreeSpace (V : Type*) := ℓ²(List V, ℂ)

def root (V : Type*) [DecidableEq V] : TreeSpace V := lp.single 2 [] 1

def parentTerm {V : Type*} [DecidableEq V] (C : List V → Finset V) (f : TreeSpace V) :
    List V → ℂ
  | [] => 0
  | x :: l => if x ∈ C l then f l else 0

end Virial.Spectral
