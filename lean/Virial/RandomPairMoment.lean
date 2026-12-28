import Virial.RandomCondition
import Virial.RandomAggregate
import Virial.RandomInvert
import Virial.RandomStub

/-! From overlaps of complete stub choices to the pairing second moment. -/
noncomputable section
open Finset
namespace Virial.RandomMatching

def pairRatio {n r : ℕ} (p : Pairing n r) (i : ℕ) : ℝ :=
  stubCount p i / pairingMean n r i

variable {n q r j i : ℕ}

theorem pairRatio_simple {p : Pairing n r} (hp : SimplePair p) (i : ℕ) :
    pairRatio p i = normalized r (pairGraph p) i := by
  rw [pairRatio, normalized, stubCount_of_simple hp]

theorem pairRatio_formula (hr : 0 < r) (hi : i ≤ n) (p : Pairing n r) :
    pairRatio p i = scale (r*n) n i * stubCount p i / ((r:ℝ)^i)^2 := by
  have h : i ≤ r*n := hi.trans (Nat.le_mul_of_pos_left _ hr)
  have hc : 0 < ((r*n).choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h)
  have hn : 0 < (n.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi)
  have hf : 0 < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [pairRatio, pairingMean, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    scale, Nat.mul_comm 2 i, pow_mul]
  field_simp

theorem pairRatio_overlap (hr : 0 < r) (hi : i ≤ n) (p : Pairing n r) :
    pairRatio p i =
      overlapTotal (stubGraph (n := n) (r := r)) p (fun t => kernel (r*n) n t i)
        * (((r:ℝ)^n)^2)⁻¹ := by
  have he : (∑ f : Fin n → Fin r, ∑ g : Fin n → Fin r,
      ((stubOverlap p f g).card.choose i : ℝ)) = (stubCount p i : ℝ) * (r:ℝ)^(n-i) * (r:ℝ)^(n-i) := by
    exact_mod_cast sum_choose_stubOverlap p i
  have hw : (r:ℝ)^n = (r:ℝ)^i * (r:ℝ)^(n-i) := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  rw [pairRatio_formula hr hi]
  unfold overlapTotal kernel
  simp only [← mul_sum]
  change _ = scale _ _ _ * (∑ f : Fin n → Fin r, ∑ g : Fin n → Fin r,
    ((stubOverlap p f g).card.choose i : ℝ)) * _
  rw [he, hw]
  field_simp

theorem pairRatio_coord (hq : 2 ≤ q) (hj : j ≤ n) (p : Pairing n (q+1)) :
    coord n q (pairRatio p) j =
      overlapTotal stubGraph p (zonal n q j) * ((((q+1 : ℕ):ℝ)^n)^2)⁻¹ := by
  rw [← coord_overlap hq hj]
  exact coord_congr fun i hi => pairRatio_overlap (by omega) (hi.trans hj) p

theorem coord_kernel_end (hq : 2 ≤ q) (hj : 1 ≤ j) (hjn : j ≤ n) :
    zonal n q j n = radialDim n q j := by
  rw [zonal, ← coord_radial_one hq hj hjn]
  refine coord_congr fun t ht => ?_
  have h : 0 < (n.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (ht.trans hjn))
  rw [kernel, scale, radialMean, one_pow, mul_one]
  field_simp

theorem coord_pairRatio_refl (hq : 2 ≤ q) (hj : 1 ≤ j) (hjn : j ≤ n) :
    coord n q (pairRatio (Equiv.refl (Fin n × Fin (q+1)))) j =
      radialDim n q j * shiftedSum q n j / ((q*n).choose j : ℝ) := by
  rw [← coord_radial_inv hq hj hjn]
  refine coord_congr fun t ht => ?_
  have h : 0 < (n.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (ht.trans hjn))
  rw [pairRatio_formula (by omega) (ht.trans hjn), stubCount_refl, Nat.cast_mul,
    Nat.cast_pow, radialMean, Nat.cast_succ, scale, inv_pow]
  field_simp

/-- Exact unconditioned second moment, with common factors left intact. -/
theorem pairing_coord_identity (hq : 2 ≤ q) (hj : 1 ≤ j) (hjn : j ≤ n) :
    radialDim n q j * (∑ p : Pairing n (q+1), (coord n q (pairRatio p) j)^2) =
      (Fintype.card (Pairing n (q+1)):ℝ) *
      (radialDim n q j * shiftedSum q n j / ((q*n).choose j : ℝ))^2 := by
  have hN : Fintype.card (Fin n × Fin (q+1)) = (q+1)*n := by simp [Nat.mul_comm]
  have e := overlap_covariance hq hjn hN (stubGraph (n := n) (r := q+1)) card_stubGraph
  rw [← coord_pairRatio_refl hq hj hjn, ← coord_kernel_end hq hj hjn]
  simp_rw [pairRatio_coord hq hjn, mul_pow]
  let d := ((((q+1 : ℕ):ℝ)^n)^2)⁻¹
  simp only [← sum_mul, ← mul_assoc]
  exact congrArg (fun x : ℝ => x * d^2) e

/-- Every level occurring in this proof has strictly positive multiplicity. -/
theorem radialDim_pos (hq : 2 ≤ q) (hj : 1 ≤ j) (hjn : j ≤ n) :
    0 < radialDim n q j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  let N := (q+1)*n
  have h : 2*(i+1) ≤ N := (Nat.mul_le_mul_left 2 hjn).trans
    (Nat.mul_le_mul_right n (by omega))
  have hc : 0 < (N.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have he : (i : ℝ) + 1 < (N : ℝ) - i := by
    have : 2 * ((i:ℝ)+1) ≤ N := by exact_mod_cast h
    linarith
  apply sub_pos.mpr
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < (i:ℝ)+1)).mp
  change ((i : ℝ)+1) * N.choose i < ((i : ℝ)+1) * N.choose (i+1)
  rw [choose_step_real]
  exact mul_lt_mul_of_pos_right he hc

theorem pairing_coord_second (hq : 2 ≤ q) (hj : 1 ≤ j) (hjn : j ≤ n) :
    (∑ p : Pairing n (q+1), (coord n q (pairRatio p) j)^2) =
      (Fintype.card (Pairing n (q+1)):ℝ) *
      (Real.sqrt (radialDim n q j) * shiftedSum q n j / ((q*n).choose j : ℝ))^2 := by
  have hd := radialDim_pos hq hj hjn
  apply mul_left_cancel₀ hd.ne'
  rw [pairing_coord_identity hq hj hjn, div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hd.le]
  ring

theorem pairing_coord_decay (hq : 2 ≤ q) (hj : 1 ≤ j) (hjn : j ≤ n) :
    (∑ p : Pairing n (q+1), (coord n q (pairRatio p) j)^2) ≤
      (Fintype.card (Pairing n (q+1)):ℝ) *
        (2 * Real.exp 2 * ((j:ℝ)+1) * (2 * Real.sqrt q / ((q:ℝ)+1))^j)^2 := by
  rw [pairing_coord_second hq hj hjn]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 2) (by positivity)
  · have := shiftedSum_nonneg hq hj hjn
    positivity
  · refine (shifted_amplitude_le hq hj hjn).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ j), sq_nonneg (Real.sqrt j - 1)]

end Virial.RandomMatching
