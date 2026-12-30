import Virial.RandomBassCharpoly

/-!
The Klein four relation for bipartite graphs, in biadjacency coordinates.
The three two-sheeted quotients together have the adjacency spectrum of
two copies of the base and its four-sheeted cover. Compare Parzanchevski,
"On G-sets and isospectrality", §4.2. No sign or regularity assumption
is required for this identity.
-/
noncomputable section
open Matrix Polynomial
namespace Virial.RandomMatching.Witness

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def join (A : Matrix I I ℝ) (B : Matrix J J ℝ) : Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  fromBlocks A 0 0 B

def cover (A B : Matrix I I ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  fromBlocks A B B A

def adjacency (A : Matrix I I ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  fromBlocks 0 A Aᵀ 0

def spectrum (A : Matrix I I ℝ) (t : ℝ) : ℝ :=
  (t ^ 2 • (1 : Matrix I I ℝ) - A * Aᵀ).det

theorem eval_adj (A : Matrix I I ℝ) {t : ℝ} (ht : t ≠ 0) :
    (adjacency A).charpoly.eval t = spectrum A t := by
  let D := t • (1 : Matrix I I ℝ)
  have hD : D.det ≠ 0 := by
    simp [D, ht]
  have h : t • (1 : Matrix (I ⊕ I) (I ⊕ I) ℝ) - adjacency A =
      fromBlocks D (-A) (-Aᵀ) D := by
    rw [← fromBlocks_one, fromBlocks_smul]
    simp [adjacency, D, sub_eq_add_neg, fromBlocks_add, fromBlocks_neg]
  have he : fromBlocks D (-A) (-Aᵀ) D * fromBlocks D 0 Aᵀ (1 : Matrix I I ℝ) =
      fromBlocks (t ^ 2 • (1 : Matrix I I ℝ) - A * Aᵀ) (-A) 0 D := by
    simp [fromBlocks_multiply, D, smul_smul,
      sub_eq_add_neg, sq]
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, mul_one] at hd
  rw [Inverse.Bass.eval_matrix, h]
  exact mul_right_cancel₀ hD hd

theorem cospectral {A : Matrix I I ℝ} {B : Matrix J J ℝ}
    (h : ∀ t, spectrum A t = spectrum B t) :
    (adjacency A).charpoly = (adjacency B).charpoly := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
  apply Polynomial.funext
  intro t
  by_cases ht : t = 0
  · simp [ht]
  rw [Polynomial.eval_mul, Polynomial.eval_mul, eval_adj _ ht, eval_adj _ ht, h]

theorem spectrum_join (A : Matrix I I ℝ) (B : Matrix J J ℝ) (t : ℝ) :
    spectrum (join A B) t = spectrum A t * spectrum B t := by
  unfold spectrum join
  rw [← fromBlocks_one (l := I) (m := J), fromBlocks_smul]
  simp [fromBlocks_transpose, fromBlocks_multiply, sub_eq_add_neg,
    fromBlocks_neg, fromBlocks_add, det_fromBlocks_zero₂₁]

theorem det_cover (A B : Matrix I I ℝ) :
    (cover A B).det = (A - B).det * (A + B).det := by
  let U : Matrix I I ℝ := 1
  have he : fromBlocks U (-U) 0 U * (cover A B * fromBlocks U U 0 U) =
      fromBlocks (A - B) 0 B (A + B) := by
    simp [U, cover, fromBlocks_multiply, sub_eq_add_neg, add_comm B A]
    abel
  have hd := congrArg Matrix.det he
  rw [det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁,
    det_fromBlocks_zero₁₂] at hd
  simpa [U] using hd

theorem spectrum_cover (A B : Matrix I I ℝ) (t : ℝ) :
    spectrum (cover A B) t = spectrum (A - B) t * spectrum (A + B) t := by
  let D := t ^ 2 • (1 : Matrix I I ℝ) - (A * Aᵀ + B * Bᵀ)
  let E := -(A * Bᵀ + B * Aᵀ)
  have he : t ^ 2 • (1 : Matrix (I ⊕ I) (I ⊕ I) ℝ) - cover A B * (cover A B)ᵀ =
      cover D E := by
    rw [← fromBlocks_one, fromBlocks_smul]
    simp [cover, fromBlocks_transpose, fromBlocks_multiply,
      sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, D, E, add_comm (B * Aᵀ),
      add_comm (B * Bᵀ)]
  have hm : D - E = t ^ 2 • (1 : Matrix I I ℝ) - (A - B) * (A - B)ᵀ := by
    simp only [D, E, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hp : D + E = t ^ 2 • (1 : Matrix I I ℝ) - (A + B) * (A + B)ᵀ := by
    simp only [D, E, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
    abel
  unfold spectrum
  rw [he, det_cover, hm, hp]

def three (E F G : Matrix I I ℝ) :=
  join (join (cover (E + F) G) (cover (E + G) F)) (cover E (F + G))

def four (E F G : Matrix I I ℝ) :=
  cover (cover E F) (cover 0 G)

def twins (E F G : Matrix I I ℝ) :=
  join (join (E + F + G) (E + F + G)) (four E F G)

theorem klein_values (E F G : Matrix I I ℝ) (t : ℝ) :
    spectrum (three E F G) t = spectrum (twins E F G) t := by
  have hp : cover E F + cover 0 G = cover E (F + G) := by
    simp [cover, fromBlocks_add]
  have hm : cover E F - cover 0 G = cover E (F - G) := by
    simp [cover, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  unfold three twins four
  simp only [spectrum_join, spectrum_cover, hm, hp]
  rw [show E - (F - G) = E + G - F by abel,
    show E + (F - G) = E + F - G by abel,
    show E + G + F = E + F + G by abel, ← add_assoc E F G]
  ring

theorem klein_four (E F G : Matrix I I ℝ) :
    (adjacency (three E F G)).charpoly = (adjacency (twins E F G)).charpoly :=
  cospectral (klein_values E F G)

end Virial.RandomMatching.Witness
