import Virial.RandomCoordinates

/-!
A finite kernel route to the pairing second moment.  In the intended
application K i is the transition kernel obtained by retaining i points
of an n-set and filling it back up uniformly.  P j are its triangular
coordinates.  The lemmas here take the triangular multiplication rule,
permutation invariance and the orbit expansion as explicit inputs.
-/

noncomputable section
open Finset
open scoped Matrix

namespace Virial.RandomMatching

section Resolution

variable {n q : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
  {K P : ℕ → A}

/-- A resolution in the normalized level basis, truncated at the row index. -/
def Resolves (n q : ℕ) (K P : ℕ → A) : Prop :=
  ∀ i, i ≤ n → K i = ∑ t ∈ range (i+1), level n t q i • P t

theorem Resolves.scalar (h : Resolves n q K P) (hq : 2 ≤ q)
    (f : A →ₗ[ℝ] ℝ) {j : ℕ} (hj : j ≤ n) :
    coord n q (fun i => f (K i)) j = f (P j) := by
  refine coord_unique hq _ (fun t => f (P t)) ?_ j hj
  intro i hi
  rw [h i hi, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm (level n _ _ _)]
  refine sum_subset (range_mono (Nat.succ_le_succ hi)) ?_
  intro t _ ht
  rw [mem_range] at ht
  rw [level_zero_of_lt (show i < t by omega), mul_zero]

private theorem resolution_unique (hq : 2 ≤ q) {U V : ℕ → A}
    (h : ∀ i, i ≤ n →
      (∑ t ∈ range (i+1), level n t q i • U t) =
      ∑ t ∈ range (i+1), level n t q i • V t) :
    ∀ j, j ≤ n → U j = V j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have he : (∑ t ∈ range j, level n t q j • U t) =
        ∑ t ∈ range j, level n t q j • V t :=
      sum_congr rfl fun t ht => by
        have ht' := mem_range.mp ht
        rw [ih t ht' (by omega)]
    have hd := h j hj
    rw [sum_range_succ, sum_range_succ, he] at hd
    have hc := congrArg (fun x : A => (level n j q j)⁻¹ • x) (add_left_cancel hd)
    simpa only [smul_smul, inv_mul_cancel₀ (level_diag hj hq).ne', one_smul] using hc

/-- The triangular action on the coordinate kernels gives mutually
orthogonal idempotents. The ambient algebra need not be commutative. -/
theorem orthogonal_of_triangular (hq : 2 ≤ q) (h : Resolves n q K P)
    (lower : ∀ i, i ≤ n → ∀ s, s ≤ n → ∃ c : ℕ → ℝ,
      K i * P s - level n s q i • P s = ∑ t ∈ range s, c t • P t) :
    ∀ s, s ≤ n → ∀ j, j ≤ n → P j * P s = if j = s then P s else 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs
    have act (i : ℕ) (hi : i ≤ n) : K i * P s = level n s q i • P s := by
      obtain ⟨c, hc⟩ := lower i hi s hs
      refine sub_eq_zero.mp (hc.trans (sum_eq_zero ?_))
      intro t ht
      have ht' := mem_range.mp ht
      have hp := ih t ht' (by omega : t ≤ n)
      have he : P s * P t = 0 := by rw [hp s hs, if_neg (by omega : s ≠ t)]
      have hz : (K i * P s - level n s q i • P s) * P t = 0 := by
        rw [sub_mul, mul_assoc, smul_mul_assoc, he, mul_zero, smul_zero, sub_self]
      rw [hc, sum_mul, sum_eq_single_of_mem t ht] at hz
      · rw [smul_mul_assoc, hp t (by omega), if_pos rfl] at hz
        exact hz
      · intro b hb hbt
        have hb' := mem_range.mp hb
        rw [smul_mul_assoc, hp b (by omega), if_neg hbt, smul_zero]
    refine resolution_unique (n := n) (U := fun t => P t * P s)
      (V := fun t => if t = s then P s else 0) hq ?_
    intro i hi
    have ha := act i hi
    rw [h i hi, sum_mul] at ha
    simp only [smul_mul_assoc] at ha
    rw [ha]
    change level n s q i • P s = ∑ t ∈ range (i+1), level n t q i • (if t = s then P s else 0)
    by_cases hsi : s ≤ i
    · rw [sum_eq_single_of_mem s (mem_range.mpr (by omega : s < i+1)), if_pos rfl]
      intro b _ hbs
      rw [if_neg hbs, smul_zero]
    · rw [level_zero_of_lt (by omega : i < s), zero_smul]
      exact (sum_eq_zero fun b hb => by
        have hb' := mem_range.mp hb
        rw [if_neg (by omega : b ≠ s), smul_zero]).symm

end Resolution

section Orbit

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

/-- Evaluate a kernel between column vectors. -/
def pairForm (x y : Matrix ι Unit ℝ) : Matrix ι ι ℝ →ₗ[ℝ] ℝ where
  toFun M := (xᵀ * M * y) () ()
  map_add' M N := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  map_smul' a M := by simp [Matrix.mul_smul, Matrix.smul_mul]

theorem pairForm_square (x y : Matrix ι Unit ℝ) (B : Matrix ι ι ℝ) (hs : Bᵀ = B) :
    pairForm x x (B * ((y * yᵀ) * B)) = (pairForm x y B)^2 := by
  have ht : (xᵀ * B * y)ᵀ = yᵀ * B * x := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hs, Matrix.mul_assoc]
  have he : xᵀ * (B * ((y * yᵀ) * B)) * x = (xᵀ * B * y) * (xᵀ * B * y)ᵀ := by
    rw [ht]
    simp only [Matrix.mul_assoc]
  change (xᵀ * (B * ((y * yᵀ) * B)) * x) () () = ((xᵀ * B * y) () ())^2
  rw [he, Matrix.mul_apply, Fintype.sum_unique, sq]
  rfl

/-- Exact second moment in the pairing space, in undivided form.
The orbit vectors have common projected norm, and their summed outer
product belongs to the kernel span. No distributional limit is used. -/
theorem orbit_coord_second [DecidableEq ι] {n q j : ℕ} {K P : ℕ → Matrix ι ι ℝ}
    (hq : 2 ≤ q) (hj : j ≤ n) (h : Resolves n q K P)
    (lower : ∀ i, i ≤ n → ∀ s, s ≤ n → ∃ c : ℕ → ℝ,
      K i * P s - level n s q i • P s = ∑ t ∈ range s, c t • P t)
    (x : Matrix ι Unit ℝ) (y : Ω → Matrix ι Unit ℝ)
    (hs : (P j)ᵀ = P j)
    (hinv : ∀ w, Matrix.trace ((y w * (y w)ᵀ) * P j) = pairForm x x (P j))
    (hspan : ∃ c : ℕ → ℝ,
      (∑ w, y w * (y w)ᵀ) = ∑ t ∈ range (n+1), c t • P t) :
    Matrix.trace (P j) * (∑ w, (coord n q (fun i => pairForm x (y w) (K i)) j)^2) =
      (Fintype.card Ω : ℝ) * (coord n q (fun i => pairForm x x (K i)) j)^2 := by
  obtain ⟨c, hc⟩ := hspan
  have ho := orthogonal_of_triangular hq h lower j hj
  have hid : P j * P j = P j := by rw [ho j hj, if_pos rfl]
  have he : (∑ w, (y w * (y w)ᵀ) * P j) = c j • P j := by
    rw [← sum_mul, hc, sum_mul, sum_eq_single_of_mem j (mem_range.mpr (by omega : j < n+1)),
      smul_mul_assoc, hid]
    intro b hb hbj
    have hb' := mem_range.mp hb
    rw [smul_mul_assoc, ho b (by omega), if_neg hbj, smul_zero]
  have htrace := congrArg Matrix.trace he
  rw [Matrix.trace_sum, Matrix.trace_smul] at htrace
  simp only [hinv, sum_const, card_univ, nsmul_eq_mul, smul_eq_mul] at htrace
  have hh : (∑ w, (pairForm x (y w) (P j))^2) = c j * pairForm x x (P j) := by
    simp_rw [← pairForm_square x _ _ hs]
    rw [← map_sum, ← Finset.mul_sum, he, mul_smul_comm, hid, map_smul, smul_eq_mul]
  simp_rw [h.scalar hq _ hj]
  rw [hh]
  linear_combination -(pairForm x x (P j)) * htrace

end Orbit
end Virial.RandomMatching
