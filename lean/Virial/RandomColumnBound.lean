import Virial.RandomTruncation

/-!
# Perturbation of the triangular Newton columns

The column of index s is written as z^s times U s after substitution.
Differentiation uses one extra coefficient, which is available because
the next retained degree drops by one. The argument is deterministic.
-/

noncomputable section
open Finset
namespace Virial.RandomMatching

variable {n m s : ℕ} {K ε : ℝ}
variable {H J D : ℕ → ℝ} {U : ℕ → ℕ → ℝ}

def columnDeriv (A : ℕ → ℝ) (j : ℕ) : ℝ := ((j : ℝ) + 1) * A (j+1)

/-- The normalized column recurrence through the retained degrees. -/
def ColumnStep (n m : ℕ) (H J : ℕ → ℝ) (U : ℕ → ℕ → ℝ) : Prop :=
  ∀ s, s < m → ∀ j, j < m-s → U (s+1) j = U s j +
    (truncConv H (columnDeriv (U s)) j + (s : ℝ) * truncConv J (U s) j) / ((n : ℝ)-s)

theorem columnDeriv_mass (d : ℕ) (A : ℕ → ℝ) :
    truncMass d (columnDeriv A) ≤ ((d : ℝ)+1) * truncMass (d+1) A := by
  unfold truncMass
  rw [sum_range_succ' (fun i => |A i|) (d+1), mul_add, mul_sum]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  refine sum_le_sum fun i hi => ?_
  have h : (i : ℝ) ≤ d := by exact_mod_cast mem_range_succ_iff.mp hi
  rw [columnDeriv, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i : ℝ)+1)]
  exact mul_le_mul_of_nonneg_right (add_le_add h le_rfl) (abs_nonneg _)

private theorem column_increment (hm : 2*m ≤ n)
    (hK : truncMass m H + truncMass m J ≤ K) (hstep : ColumnStep n m H J U)
    (hs : s < m) :
    truncMass (m-(s+1)) (fun j => U (s+1) j - U s j) ≤
      2*K*m/n * truncMass (m-s) (U s) := by
  let d := m-(s+1)
  have hd : d+1 = m-s := by dsimp [d]; omega
  have hdm : d ≤ m := by omega
  have hsn : (s : ℝ) < n := by exact_mod_cast (show s < n by omega)
  have hns := sub_pos.mpr hsn
  have hn : (0 : ℝ) < n := lt_of_le_of_lt (Nat.cast_nonneg s) hsn
  have hhalf : (n : ℝ) ≤ 2*((n : ℝ)-s) := by
    have he : 2*(s : ℝ) ≤ n := by exact_mod_cast (show 2*s ≤ n by omega)
    linarith only [he]
  have hK0 := (add_nonneg (truncMass_nonneg m H) (truncMass_nonneg m J)).trans hK
  let V := truncMass (m-s) (U s)
  have hv : 0 ≤ V := truncMass_nonneg _ _
  let F := truncConv H (columnDeriv (U s))
  let G := truncConv J (U s)
  have hder : truncMass d (columnDeriv (U s)) ≤ (m : ℝ)*V := by
    refine (columnDeriv_mass d _).trans ?_
    rw [hd]
    refine mul_le_mul_of_nonneg_right ?_ hv
    exact_mod_cast (show d+1 ≤ m by omega)
  have hF : truncMass d F ≤ truncMass m H * ((m : ℝ)*V) :=
    (truncMass_conv d H _).trans
      (mul_le_mul (truncMass_mono hdm H) hder (truncMass_nonneg _ _) (truncMass_nonneg _ _))
  have hG : truncMass d G ≤ truncMass m J * V :=
    (truncMass_conv d J _).trans
      (mul_le_mul (truncMass_mono hdm J) (truncMass_mono (by omega : d ≤ m-s) (U s))
        (truncMass_nonneg _ _) (truncMass_nonneg _ _))
  have hFG : truncMass d (fun j => F j + (s : ℝ)*G j) ≤ K*m*V := by
    refine (truncMass_add d F (fun j => (s : ℝ)*G j)).trans ?_
    rw [truncMass_scale, abs_of_nonneg (Nat.cast_nonneg s)]
    calc
      _ ≤ truncMass m H * ((m : ℝ)*V) + (m : ℝ)*(truncMass m J * V) :=
        add_le_add hF (mul_le_mul (Nat.cast_le.mpr hs.le) hG
          (truncMass_nonneg d G) (Nat.cast_nonneg m))
      _ = (truncMass m H + truncMass m J) * ((m : ℝ)*V) := by ring
      _ ≤ _ := by
        rw [mul_assoc K]
        exact mul_le_mul_of_nonneg_right hK (mul_nonneg (Nat.cast_nonneg m) hv)
  calc
    _ = truncMass d (fun j => ((n : ℝ)-s)⁻¹ * (F j + (s : ℝ)*G j)) := by
      unfold truncMass
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      dsimp only
      rw [hstep s hs j (by omega), add_sub_cancel_left, div_eq_mul_inv, mul_comm]
    _ ≤ ((n : ℝ)-s)⁻¹ * (K*m*V) := by
      rw [truncMass_scale, abs_of_pos (inv_pos.mpr hns)]
      exact mul_le_mul_of_nonneg_left hFG (inv_pos.mpr hns).le
    _ ≤ (2*K*m/n)*V := by
      rw [mul_comm (((n : ℝ)-s)⁻¹), ← div_eq_mul_inv,
        div_mul_eq_mul_div, div_le_div_iff₀ hns hn]
      calc
        _ ≤ K*m*V * (2*((n : ℝ)-s)) := mul_le_mul_of_nonneg_left hhalf (by positivity)
        _ = _ := by ring

/-- Induct on the distance from the initial column. The smallness
assumption keeps each successive mass below twice the initial mass. -/
private theorem column_walk {C : ℝ} (hC : 0 ≤ C) (hsmall : (m : ℝ)*(2*C) ≤ 1)
    (hinc : ∀ t, t < m → truncMass (m-(t+1)) (fun j => U (t+1) j - U t j) ≤
      C * truncMass (m-t) (U t)) (hs : s ≤ m) :
    truncMass (m-s) (fun j => U s j - U 0 j) ≤
      (s : ℝ)*(2*C) * truncMass m (U 0) := by
  induction s with
  | zero => simp [truncMass]
  | succ t ih =>
    have ht : t < m := hs
    have hi := ih ht.le
    have hsmall' : (t : ℝ)*(2*C) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ m from Nat.cast_le.mpr ht.le)
        (show 0 ≤ 2*C by positivity)).trans hsmall
    have hU : truncMass (m-t) (U t) ≤ 2 * truncMass m (U 0) := by
      have hb := truncMass_mono (Nat.sub_le m t) (U 0)
      have hd := hi.trans (mul_le_mul_of_nonneg_right hsmall' (truncMass_nonneg m (U 0)))
      have hu := truncMass_add (m-t) (fun j => U t j - U 0 j) (U 0)
      simp only [sub_add_cancel] at hu
      linarith only [hu, hd, hb]
    have hnext := (hinc t ht).trans (mul_le_mul_of_nonneg_left hU hC)
    have hprev := (truncMass_mono (by omega : m-(t+1) ≤ m-t)
      (fun j => U t j - U 0 j)).trans hi
    refine (truncMass_triangle (m-(t+1)) (U (t+1)) (U t) (U 0)).trans ?_
    refine (add_le_add hnext hprev).trans_eq ?_
    rw [Nat.cast_succ]
    ring

/-- A uniform perturbation bound with the loss from the initial mean
separate from the accumulated recurrence error. -/
theorem column_perturbation (hn : 0 < n) (hm : 2*m ≤ n)
    (hK : truncMass m H + truncMass m J ≤ K)
    (hsmall : 4 * K * (m : ℝ)^2 ≤ n) (hstep : ColumnStep n m H J U)
    (hbase : truncMass m (fun j => U 0 j - D j) ≤ ε) (hs : s ≤ m) :
    truncMass (m-s) (fun j => U s j - D j) ≤
      ε + 4 * K * (m : ℝ)^2 / n * truncMass m (U 0) := by
  have hK0 := (add_nonneg (truncMass_nonneg m H) (truncMass_nonneg m J)).trans hK
  let C := 2*K*m/n
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hc : (m : ℝ)*(2*C) = 4 * K * (m : ℝ)^2 / n := by dsimp [C]; ring
  have hsmall' : (m : ℝ)*(2*C) ≤ 1 := by
    rw [hc]
    exact (div_le_one (Nat.cast_pos.mpr hn)).mpr hsmall
  have hw := column_walk (U := U) hC hsmall' (fun _ h => column_increment hm hK hstep h) hs
  have hs' := mul_le_mul_of_nonneg_right
    (show (s : ℝ) ≤ m from Nat.cast_le.mpr hs) (show 0 ≤ 2*C by positivity)
  have h1 := hw.trans (mul_le_mul_of_nonneg_right hs' (truncMass_nonneg m (U 0)))
  rw [hc] at h1
  have h2 := (truncMass_mono (Nat.sub_le m s) _).trans hbase
  refine (truncMass_triangle (m-s) (U s) (U 0) D).trans ?_
  exact (add_le_add h1 h2).trans_eq (add_comm _ _)

/-- Sum the column errors against the absolute mass of the input.
The truncation m-s is exactly the portion contributing from column s. -/
theorem column_transport (A : ℕ → ℝ)
    (hU : ∀ s, s ≤ m → truncMass (m-s) (fun j => U s j - D j) ≤ ε) :
    truncMass m (fun j => (∑ s ∈ range (j+1), A s * U s (j-s)) - truncConv A D j) ≤
      ε * truncMass m A := by
  let T := fun s j : ℕ => if s ≤ j then A s * (U s (j-s) - D (j-s)) else 0
  have he (j : ℕ) (hj : j ≤ m) :
      (∑ s ∈ range (j+1), A s * U s (j-s)) - truncConv A D j =
        ∑ s ∈ range (m+1), T s j := by
    rw [truncConv, ← sum_sub_distrib]
    calc
      _ = ∑ s ∈ range (j+1), T s j := by
        refine sum_congr rfl fun s hs => ?_
        rw [← mul_sub]
        exact (if_pos (mem_range_succ_iff.mp hs)).symm
      _ = _ := sum_subset (range_mono (Nat.succ_le_succ hj)) fun s _ hs =>
        if_neg (fun h => hs (mem_range_succ_iff.mpr h))
  calc
    _ = truncMass m (fun j => ∑ s ∈ range (m+1), T s j) := by
      unfold truncMass
      refine sum_congr rfl fun j hj => ?_
      dsimp only
      rw [he j (mem_range_succ_iff.mp hj)]
    _ ≤ ∑ s ∈ range (m+1), truncMass m (T s) := truncMass_sum _ m T
    _ ≤ _ := by
      have hA : truncMass m A = ∑ j ∈ range (m+1), |A j| := rfl
      rw [mul_comm ε, hA, sum_mul]
      refine sum_le_sum fun s hs => ?_
      have hs' := mem_range_succ_iff.mp hs
      have hz : ∑ j ∈ range s, |T s j| = 0 := by
        refine sum_eq_zero fun j hj => ?_
        simp [T, not_le.mpr (mem_range.mp hj)]
      calc
        _ = (∑ j ∈ range s, |T s j|) + ∑ j ∈ range (m-s+1), |T s (s+j)| := by
          unfold truncMass
          rw [← sum_range_add, show s+(m-s+1) = m+1 by omega]
        _ = |A s| * truncMass (m-s) (fun j => U s j - D j) := by
          rw [hz, zero_add, truncMass, mul_sum]
          simp [T, abs_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hU s hs') (abs_nonneg _)

end Virial.RandomMatching
