import Virial.RandomBicycleConnected

/-!
# Cancellation for two closed chains

The three terms are the depletion correction, loss at a vertex, and
gain from a nonempty common path. The scalar cancellation is exact,
including the truncation at the shorter length. The bilinear statement
below is conditional on the two one-sided evaluations. It does not assume
independence of the centered terms or a probabilistic limit theorem.
-/

noncomputable section
open Finset
namespace Virial.RandomMatching.Connected

/-- Twice the number of unordered port pairs meeting a fixed pair. -/
theorem port_loss {I : Type} [Fintype I] [DecidableEq I] (x y : I) (hxy : x ≠ y) :
    let U := (univ : Finset I) \ {x,y}
    Fintype.card I * (Fintype.card I - 1) - U.card * (U.card - 1) =
      2 * (2 * (Fintype.card I - 1) - 1) := by
  let S : Finset I := {x,y}
  have hs : S.card = 2 := by simp [S,hxy]
  have hi : S ⊆ univ := subset_univ _
  have hh : 2 ≤ Fintype.card I := by simpa [hs] using card_le_card hi
  change _ - (univ \ S).card * ((univ \ S).card - 1) = _
  rw [card_sdiff_of_subset hi, card_univ, hs]
  generalize Fintype.card I = d at *
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hh
  cases n with
  | zero => decide
  | succ n =>
    rw [show 2 + (n+1) - 2 = n+1 by omega, show n+1-1 = n by omega,
      show 2 + (n+1)-1 = n+2 by omega, show 2*(n+2)-1 = 2*n+3 by omega]
    apply Nat.sub_eq_of_eq_add
    ring

/-- The common path can have length one through m, where m+1 is the
shorter length. Powers have been reversed to avoid divisions. -/
def balance (q : ℝ) (m : ℕ) :=
  q^(m+1) - (2*q-1)*q^m + (q-1)^2 * ∑ r ∈ range m, q^r

theorem balance_exact (q : ℝ) (m : ℕ) : balance q m = -(q-1) := by
  induction m with
  | zero => simp [balance]; ring
  | succ m ih =>
    unfold balance at *
    rw [sum_range_succ]
    rw [pow_succ q (m+1), pow_succ q m]
    rw [pow_succ q m] at ih
    linear_combination ih

section Bilinear
variable {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- A bilinear sum at each common path length. The zero-length
contribution can include both depletion and the vertex correction. -/
def total (B : ℕ → X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (m : ℕ) (x : X) (y : Y) :=
  ∑ r ∈ range (m+1), B r x y

theorem two_sided (B : ℕ → X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (q : ℝ) (m : ℕ)
    (x u : X) (y v : Y) (a b c : ℝ)
    (hl : total B m u y = balance q m * a)
    (hr : total B m x v = balance q m * b)
    (hb : total B m u v = balance q m * c) :
    total B m x y = total B m (x-u) (y-v) - (q-1)*(a+b-c) := by
  have he : total B m (x-u) (y-v) =
      total B m x y - total B m u y - (total B m x v - total B m u v) := by
    simp only [total, map_sub, LinearMap.sub_apply, sum_sub_distrib]
  rw [he,hl,hr,hb,balance_exact]
  ring

/-- A geometric series majorizes the doubly centered interactions.
The constant does not grow with the number of allowed intersections. -/
theorem geometric_bound {z : ℝ} (hz : 0 ≤ z) (hu : z < 1) (m : ℕ) :
    ∑ r ∈ range m, z^r ≤ (1-z)⁻¹ := by
  induction m with
  | zero => simp; exact inv_nonneg.mpr (sub_nonneg.mpr hu.le)
  | succ m ih =>
    rw [sum_range_succ']
    simp only [pow_succ, ← sum_mul, pow_zero]
    refine (add_le_add_left (mul_le_mul_of_nonneg_right ih hz) _).trans_eq ?_
    have h : 1-z ≠ 0 := by linarith
    field_simp
    ring

theorem overlap_bound (B : ℕ → X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) {q z C : ℝ} (m : ℕ)
    (x u : X) (y v : Y) (a b c : ℝ)
    (hl : total B m u y = balance q m * a)
    (hr : total B m x v = balance q m * b)
    (hb : total B m u v = balance q m * c)
    (hC : 0 ≤ C) (hz : 0 ≤ z) (hu : z < 1)
    (h : ∀ r ∈ range (m+1), |B r (x-u) (y-v)| ≤ C*z^r) :
    |total B m x y| ≤ C*(1-z)⁻¹ + |(q-1)*(a+b-c)| := by
  rw [two_sided B q m x u y v a b c hl hr hb]
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  unfold total
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (geometric_bound hz hu _) hC

end Bilinear
end Virial.RandomMatching.Connected
