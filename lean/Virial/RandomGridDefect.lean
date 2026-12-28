import Virial.RandomGridProduct
import Virial.RandomLevels
import Virial.RandomTruncation

/-!
# Finite comparison of Newton and ordinary products

For basis indices a and b the top coefficient of the grid product is
choose(n-a,b) / choose(n,b). Pascal's identity bounds the missing mass
by ab/n. The full Newton norm is at most one, so deleting coefficients
above the cutoff, even when a+b exceeds it, costs no extra factor.
-/

noncomputable section
open Finset
namespace Virial.RandomMatching

variable {n m j a b : ℕ}

theorem grid_basis_coeff (ha : a ≤ n) (j : ℕ) :
    coeff n (B n a) j = if a = j then 1 else 0 := by
  have he : B n a = fun i => (n.choose a : ℝ)⁻¹ * (i.choose a : ℝ) := by
    funext i
    rw [B, div_eq_mul_inv, mul_comm]
  rw [he, coeff, diff_mul, diff_choose_at_zero]
  by_cases h : a = j
  · subst j
    have hc : (n.choose a : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero ha
    rw [if_pos rfl, mul_one, mul_inv_cancel₀ hc]
  · simp [h]

private def basisProduct (n a b : ℕ) : ℕ → ℝ :=
  coeff n (fun i => B n a i * B n b i)

private theorem basisProduct_mass (ha : a ≤ n) (hb : b ≤ n) :
    truncMass n (basisProduct n a b) ≤ 1 := by
  have h := wt_mul_le n (R := 1) le_rfl (B n a) (B n b)
  rw [wt_B ha, wt_B hb] at h
  simpa only [wt, truncMass, basisProduct, one_pow, one_mul] using h

private theorem basisProduct_top (h : a+b ≤ n) :
    basisProduct n a b (a+b) = ((n-a).choose b : ℝ) / n.choose b := by
  have ha : a ≤ n := by omega
  have hb : b ≤ n := by omega
  have hs : a+b-a = b := by omega
  unfold basisProduct
  rw [Grid.coeff_product _ _ h,
    sum_eq_single_of_mem a (mem_range_succ_iff.mpr (by omega : a ≤ a+b))]
  · rw [sum_eq_single_of_mem 0 (mem_range_succ_iff.mpr (Nat.zero_le a))]
    · have hx := Nat.choose_mul (n := n) (show a ≤ a+b by omega)
      rw [hs] at hx
      have he : (n.choose (a+b) : ℝ) * (a+b).choose a =
          (n.choose a : ℝ) * (n-a).choose b := by exact_mod_cast hx
      have hc : (n.choose a : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero ha
      have hd : (n.choose b : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hb
      simp only [Grid.gridKernel, grid_basis_coeff ha, grid_basis_coeff hb, hs, Nat.add_zero,
        Nat.choose_zero_right, Nat.cast_one, if_pos (rfl : a = a), if_pos (rfl : b = b),
        one_mul, mul_one, he]
      field_simp <;> ring
    · intro k _ hk
      rw [grid_basis_coeff hb, if_neg (by omega : b ≠ a+b-a+k), mul_zero, mul_zero]
  · intro k _ hk
    refine sum_eq_zero fun t _ => ?_
    rw [grid_basis_coeff ha, if_neg (Ne.symm hk), zero_mul, mul_zero]

/-- At most a times choose(n-1,b) of the (b+1)-sets meet the a forbidden sites. -/
private theorem choose_drop (ha : a ≤ n) (b : ℕ) :
    n.choose (b+1) ≤ (n-a).choose (b+1) + a * (n-1).choose b := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := ih (by omega)
    have hp : (n-a).choose (b+1) =
        (n-(a+1)).choose b + (n-(a+1)).choose (b+1) := by
      rw [show n-a = n-(a+1)+1 by omega, Nat.choose_succ_succ] <;> omega
    have hu := Nat.choose_le_choose b (show n-(a+1) ≤ n-1 by omega)
    rw [Nat.succ_mul]
    omega

private theorem choose_drop_scaled (ha : a ≤ n) (b : ℕ) :
    n * n.choose b ≤ n * (n-a).choose b + a*b*n.choose b := by
  cases b with
  | zero => simp
  | succ b =>
    have he : n.choose (b+1) * (b+1) = n * (n-1).choose b := by
      simpa only [Nat.choose_one_right, Nat.add_sub_cancel] using
        Nat.choose_mul (n := n) (show 1 ≤ b+1 by omega)
    calc
      _ ≤ n * ((n-a).choose (b+1) + a * (n-1).choose b) :=
        Nat.mul_le_mul_left _ (choose_drop ha b)
      _ = n * (n-a).choose (b+1) + a * (n * (n-1).choose b) := by ring
      _ = _ := by rw [← he]; ring

private theorem collision_bound (hn : 0 < n) (ha : a ≤ n) (hb : b ≤ n) :
    1 - ((n-a).choose b : ℝ) / n.choose b ≤ (a : ℝ)*b/n := by
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbr : 0 < (n.choose b : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hb)
  have hs : (n : ℝ) * n.choose b ≤
      (n : ℝ) * (n-a).choose b + (a : ℝ)*b*n.choose b := by
    exact_mod_cast choose_drop_scaled ha b
  rw [← div_self hbr.ne', ← sub_div, div_le_div_iff₀ hbr hnr]
  linarith only [hs]

private theorem mass_minus_atom (hj : j ≤ n) (A : ℕ → ℝ)
    (hA : truncMass n A ≤ 1) (hp : 0 ≤ A j) :
    truncMass n (fun i => A i - (if i = j then 1 else 0)) ≤ 2 * (1 - A j) := by
  have hu := (le_abs_self (A j)).trans ((abs_le_truncMass hj A).trans hA)
  have he (i : ℕ) : |A i - (if i = j then 1 else 0)| =
      |A i| + (if i = j then 1 - 2*A j else 0) := by
    by_cases hi : i = j
    · subst i
      simp only [if_pos (rfl : j = j), abs_of_nonpos (sub_nonpos.mpr hu), abs_of_nonneg hp]
      ring
    · simp [hi]
  have hsum : (∑ i ∈ range (n+1), if i = j then 1 - 2*A j else 0) = 1 - 2*A j := by
    rw [sum_eq_single_of_mem j (mem_range_succ_iff.mpr hj), if_pos rfl]
    exact fun i _ hi => if_neg hi
  unfold truncMass at hA ⊢
  simp only [he, sum_add_distrib, hsum]
  linarith only [hA]

private def basisDefect (n a b j : ℕ) : ℝ :=
  basisProduct n a b j - (if j = a+b then 1 else 0)

private theorem basisDefect_mass (hn : 0 < n) (hm : m ≤ n) (ha : a ≤ m) (hb : b ≤ m) :
    truncMass m (basisDefect n a b) ≤ 2 * (m : ℝ)^2 / n := by
  have haut := ha.trans hm
  have hbut := hb.trans hm
  have ht := basisProduct_mass haut hbut
  have hmul : (a : ℝ)*b ≤ (m : ℝ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul ha hb
  have hc := (collision_bound hn haut hbut).trans
    (div_le_div_of_nonneg_right hmul (Nat.cast_nonneg n))
  rw [mul_div_assoc]
  by_cases h : a+b ≤ n
  · have hp : 0 ≤ basisProduct n a b (a+b) := by rw [basisProduct_top h]; positivity
    unfold basisDefect
    refine (truncMass_mono hm _).trans ?_
    refine (mass_minus_atom h _ ht hp).trans ?_
    rw [basisProduct_top h]
    exact mul_le_mul_of_nonneg_left hc (by norm_num)
  · rw [Nat.choose_eq_zero_of_lt (by omega : n-a < b), Nat.cast_zero,
      zero_div, sub_zero] at hc
    calc
      _ = truncMass m (basisProduct n a b) := by
        unfold truncMass
        refine sum_congr rfl fun j hj => ?_
        have hj' := mem_range_succ_iff.mp hj
        rw [basisDefect, if_neg (by omega : j ≠ a+b), sub_zero]
      _ ≤ 1 := (truncMass_mono hm _).trans ht
      _ ≤ _ := by linarith only [hc]

theorem grid_diff_sum (p j x : ℕ) (g : ℕ → ℕ → ℝ) :
    diff j (fun i => ∑ a ∈ range p, g a i) x =
      ∑ a ∈ range p, diff j (g a) x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => simp only [diff, ih, sum_sub_distrib]

private theorem grid_expand (hm : m ≤ n) (hj : j ≤ m) (f g : ℕ → ℝ) :
    coeff n (fun i => f i * g i) j =
      ∑ a ∈ range (m+1), ∑ b ∈ range (m+1),
        coeff n f a * coeff n g b * basisProduct n a b j := by
  have val (u : ℕ → ℝ) (i : ℕ) (hi : i ≤ m) :
      u i = ∑ a ∈ range (m+1), coeff n u a * B n a i := by
    rw [newton_reconstruction (hi.trans hm) u]
    symm
    refine sum_subset (range_mono (Nat.succ_le_succ hm)) ?_
    intro a _ ha
    have hia : i < a := by rw [mem_range] at ha; omega
    simp [B, Nat.choose_eq_zero_of_lt hia]
  let G (a b i : ℕ) := coeff n f a * coeff n g b * (B n a i * B n b i)
  have he : diff j (fun i => f i * g i) 0 =
      diff j (fun i => ∑ a ∈ range (m+1), ∑ b ∈ range (m+1), G a b i) 0 := by
    apply diff_congr
    intro i _ hi
    have him : i ≤ m := by omega
    rw [val f i him, val g i him, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    dsimp only [G]
    ring
  rw [coeff, he, grid_diff_sum (m+1) j 0 (fun a i => ∑ b ∈ range (m+1), G a b i), mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [grid_diff_sum (m+1) j 0 (G a), mul_sum]
  refine sum_congr rfl fun b _ => ?_
  dsimp only [G]
  rw [diff_mul]
  simp only [basisProduct, coeff]
  ring

private theorem conv_expand (hj : j ≤ m) (A C : ℕ → ℝ) :
    truncConv A C j = ∑ a ∈ range (m+1), ∑ b ∈ range (m+1),
      A a * C b * (if j = a+b then 1 else 0) := by
  unfold truncConv
  calc
    _ = ∑ a ∈ range (j+1), ∑ b ∈ range (m+1),
        A a * C b * (if j = a+b then 1 else 0) := by
      refine sum_congr rfl fun a ha => ?_
      have ha' := mem_range_succ_iff.mp ha
      rw [sum_eq_single_of_mem (j-a) (mem_range_succ_iff.mpr (by omega : j-a ≤ m))]
      · rw [if_pos (by omega : j = a + (j-a)), mul_one]
      · intro b _ hb
        rw [if_neg (by omega : j ≠ a+b), mul_zero]
    _ = _ := by
      refine sum_subset (range_mono (Nat.succ_le_succ hj)) ?_
      intro a _ ha
      rw [mem_range] at ha
      refine sum_eq_zero fun b _ => ?_
      rw [if_neg (by omega : j ≠ a+b), mul_zero]

private theorem bilinear_mass (m : ℕ) (A C : ℕ → ℝ) (U : ℕ → ℕ → ℕ → ℝ) (L : ℝ)
    (hU : ∀ a, a ≤ m → ∀ b, b ≤ m → truncMass m (U a b) ≤ L) :
    truncMass m (fun j => ∑ a ∈ range (m+1), ∑ b ∈ range (m+1),
      A a * C b * U a b j) ≤ L * truncMass m A * truncMass m C := by
  refine (truncMass_sum (range (m+1)) m
    (fun a j => ∑ b ∈ range (m+1), A a * C b * U a b j)).trans ?_
  calc
    _ ≤ ∑ a ∈ range (m+1), ∑ b ∈ range (m+1), |A a| * |C b| * L := by
      refine sum_le_sum fun a ha => ?_
      refine (truncMass_sum (range (m+1)) m (fun b j => A a * C b * U a b j)).trans ?_
      refine sum_le_sum fun b hb => ?_
      rw [truncMass_scale, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (hU a (mem_range_succ_iff.mp ha) b (mem_range_succ_iff.mp hb))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := by
      simp only [truncMass, ← sum_mul, ← mul_sum]
      ring

/-- Pointwise multiplication contracts the coefficient mass on every prefix. -/
theorem grid_mul_contraction (hm : m ≤ n) (f g : ℕ → ℝ) :
    truncMass m (coeff n (fun i => f i * g i)) ≤
      truncMass m (coeff n f) * truncMass m (coeff n g) := by
  calc
    _ = truncMass m (fun j => ∑ a ∈ range (m+1), ∑ b ∈ range (m+1),
        coeff n f a * coeff n g b * basisProduct n a b j) := by
      unfold truncMass
      refine sum_congr rfl fun j hj => ?_
      rw [grid_expand hm (mem_range_succ_iff.mp hj)]
    _ ≤ 1 * truncMass m (coeff n f) * truncMass m (coeff n g) :=
      bilinear_mass m _ _ (basisProduct n) 1 fun _ ha _ hb =>
        (truncMass_mono hm _).trans (basisProduct_mass (ha.trans hm) (hb.trans hm))
    _ = _ := by rw [one_mul]

/-- The finite product defect includes inputs whose degrees sum past m or n. -/
theorem grid_mul_defect (hn : 0 < n) (hm : m ≤ n) (f g : ℕ → ℝ) :
    truncMass m (fun j => coeff n (fun i => f i * g i) j -
      truncConv (coeff n f) (coeff n g) j) ≤
      2 * (m : ℝ)^2 / n * truncMass m (coeff n f) * truncMass m (coeff n g) := by
  calc
    _ = truncMass m (fun j => ∑ a ∈ range (m+1), ∑ b ∈ range (m+1),
        coeff n f a * coeff n g b * basisDefect n a b j) := by
      unfold truncMass
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range_succ_iff.mp hj
      rw [grid_expand hm hj', conv_expand hj']
      simp only [basisDefect, mul_sub, sum_sub_distrib]
    _ ≤ _ := bilinear_mass m _ _ (basisDefect n) _ fun _ ha _ hb =>
      basisDefect_mass hn hm ha hb

end Virial.RandomMatching
