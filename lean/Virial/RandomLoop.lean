import Virial.RandomSquare

/-!
# The pairing loop coefficients

A stub subset contributes a product of two identical one-side weights.
Each weight is a product over rows. Singleton rows make it vanish.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching

variable {n r : ℕ}

def rowWt (s : Finset (Fin n × Fin r)) : ℝ :=
  ∏ i : Fin n, (1 - ((s.filter (fun a => a.1 = i)).card : ℝ))

def loopCoeff (p : Pairing n r) (k : ℕ) : ℝ :=
  ∑ s ∈ (univ : Finset (Fin n × Fin r)).powersetCard k, rowWt s * rowWt (s.map p.toEmbedding)

def loopT (r : ℕ) : PowerSeries ℝ :=
  PowerSeries.X * ((1 - PowerSeries.C ((r : ℝ) - 1) * PowerSeries.X)⁻¹)^2

def loopA (n r : ℕ) : PowerSeries ℝ :=
  (1 - PowerSeries.C ((r : ℝ) - 1) * PowerSeries.X)^(2*n) *
    (1 + PowerSeries.X)^((r-2)*n)

@[simp] theorem rowWt_empty : rowWt (∅ : Finset (Fin n × Fin r)) = 1 := by
  simp [rowWt]

@[simp] theorem loopCoeff_zero (p : Pairing n r) : loopCoeff p 0 = 1 := by
  simp [loopCoeff]

end Virial.RandomMatching
