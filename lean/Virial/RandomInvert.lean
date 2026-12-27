import Virial.RandomCoordinates
import Virial.RandomShift

/-!
# Inverting the radial mean

Multiply the first j+1 rows by choose(N-i,j-1) and take the j-th forward
difference. Every earlier column vanishes by Pascal recursion. The last
column is supported at the endpoint. This gives a single finite formula
for both the trace and the mean of the identity pairing.
-/

noncomputable section
open Finset

namespace Virial.RandomMatching

def radialMean (n q : ℕ) (a : ℝ) (i : ℕ) : ℝ :=
  (((q+1)*n).choose i : ℝ) / n.choose i * a^i

def radialDim (n q j : ℕ) : ℝ :=
  (((q+1)*n).choose j : ℝ) - ((q+1)*n).choose (j-1)

namespace Radial

variable {n q j : ℕ}

theorem diff_explicit (f : ℕ → ℝ) (j b : ℕ) :
    diff j f b = ∑ i ∈ range (j+1), (j.choose i : ℝ) * ((-1 : ℝ)^(j-i) * f (b+i)) := by
  induction j generalizing b with
  | zero => simp [diff]
  | succ j ih =>
    rw [diff, ih, ih, Finset.sum_choose_succ_mul (fun i k => (-1 : ℝ)^k * f (b+i)) j,
      ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hij := mem_range_succ_iff.mp hi
    rw [show j+1-i = j-i+1 by omega, pow_succ, show b+1+i = b+(i+1) by omega]
    ring

private lemma diff_end (f : ℕ → ℝ) (j : ℕ) (hf : ∀ i, i < j → f i = 0) :
    diff j f 0 = f j := by
  rw [diff_explicit, sum_eq_single_of_mem j (mem_range_succ_iff.mpr le_rfl)]
  · simp
  · intro i hi hne
    have hij := mem_range_succ_iff.mp hi
    rw [Nat.zero_add, hf i (by omega), mul_zero, mul_zero]

private lemma diff_sum (m j b : ℕ) (g : ℕ → ℕ → ℝ) :
    diff j (fun i => ∑ s ∈ range m, g s i) b =
      ∑ s ∈ range m, diff j (g s) b := by
  induction j generalizing b with
  | zero => rfl
  | succ j ih => simp only [diff, ih, sum_sub_distrib]

private def splitBinom (B s t i : ℕ) : ℝ :=
  (i.choose s : ℝ) * (B-i).choose t

private lemma diff_split {B s t : ℕ} (hB : j ≤ B) (hst : s+t < j) :
    diff j (splitBinom B s t) 0 = 0 := by
  induction j generalizing B s t with
  | zero => omega
  | succ j ih =>
    cases t with
    | zero =>
      have he : splitBinom B s 0 = fun i => (i.choose s : ℝ) := by
        funext i
        simp [splitBinom]
      rw [he, diff_choose_at_zero, if_neg (by omega)]
    | succ t =>
      rw [diff_succ_left]
      cases s with
      | zero =>
        have he : diff j (diff 1 (splitBinom B 0 (t+1))) 0 =
            diff j (fun i => (-1) * splitBinom (B-1) 0 t i) 0 := by
          apply diff_congr
          intro i _ hi
          rw [diff_one]
          simp only [splitBinom, Nat.choose_zero_right, Nat.cast_one, one_mul]
          rw [show B-(i+1) = B-1-i by omega, show B-i = B-1-i+1 by omega,
            Nat.choose_succ_succ', Nat.cast_add]
          ring
        rw [he, diff_mul, ih (by omega) (by omega), mul_zero]
      | succ s =>
        have he : diff j (diff 1 (splitBinom B (s+1) (t+1))) 0 =
            diff j (fun i => splitBinom (B-1) s (t+1) i -
              splitBinom (B-1) (s+1) t i) 0 := by
          apply diff_congr
          intro i _ hi
          rw [diff_one]
          simp only [splitBinom]
          rw [show B-(i+1) = B-1-i by omega, show B-i = B-1-i+1 by omega,
            Nat.choose_succ_succ' i s, Nat.choose_succ_succ' (B-1-i) t,
            Nat.cast_add, Nat.cast_add]
          ring
        rw [he, diff_sub, ih (by omega) (by omega), ih (by omega) (by omega), sub_self]

private def weight (n q j i : ℕ) : ℝ := (((q+1)*n-i).choose (j-1) : ℝ)

private lemma lower {s : ℕ} (hq : 2 ≤ q) (hjn : j ≤ n) (hs : s < j) :
    diff j (fun i => weight n q j i * level n s q i) 0 = 0 := by
  have hnq : n ≤ q*n := Nat.le_mul_of_pos_left _ (by omega)
  have hN : n+n ≤ (q+1)*n := by rw [Nat.add_mul, one_mul]; omega
  have hsn : s ≤ n := by omega
  have hsk : s ≤ j-1 := by omega
  let c := ((q*n).choose s : ℝ) / n.choose s / (j-1).choose s
  have he : diff j (fun i => weight n q j i * level n s q i) 0 =
      diff j (fun i => c * splitBinom ((q+1)*n-s) s (j-1-s) i) 0 := by
    apply diff_congr
    intro i _ hi
    have hi' : i ≤ n := by omega
    have hh : s ≤ (q+1)*n-i := by omega
    have hn : 0 < (n.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hsn)
    have hb : 0 < (((q+1)*n-i).choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hh)
    have hq' : 0 < ((q*n).choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hsn.trans hnq))
    have hk : 0 < ((j-1).choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hsk)
    have hprod : weight n q j i * ((j-1).choose s : ℝ) =
        (((q+1)*n-i).choose s : ℝ) * ((q+1)*n-s-i).choose (j-1-s) := by
      unfold weight
      rw [show (q+1)*n-s-i = (q+1)*n-i-s by omega]
      exact_mod_cast Nat.choose_mul (n := (q+1)*n-i) hsk
    rw [level_eq_choose hsn hi' hq, (eq_div_iff hk.ne').mpr hprod]
    dsimp only [c, splitBinom]
    field_simp <;> ring
  rw [he, diff_mul, diff_split (by omega) (by omega), mul_zero]

/-- Extract one coordinate without applying a difference beyond the available grid. -/
private lemma extract (hq : 2 ≤ q) (hjn : j ≤ n) (f : ℕ → ℝ) :
    diff j (fun i => weight n q j i * f i) 0 =
      coord n q f j * (weight n q j j * level n j q j) := by
  let g (s i : ℕ) := weight n q j i * level n s q i
  let u (s i : ℕ) := coord n q f s * g s i
  have he : diff j (fun i => weight n q j i * f i) 0 =
      diff j (fun i => ∑ s ∈ range (j+1), u s i) 0 := by
    apply diff_congr
    intro i _ hi
    have hi' : i ≤ n := by omega
    rw [level_expansion hi' hq f, mul_sum]
    calc
      _ = ∑ s ∈ range (j+1), weight n q j i * (coord n q f s * level n s q i) := by
        symm
        refine sum_subset (range_mono (by omega)) ?_
        intro s _ hs
        rw [mem_range] at hs
        rw [level_zero_of_lt (by omega : i < s), mul_zero, mul_zero]
      _ = _ := by
        refine sum_congr rfl fun s _ => ?_
        dsimp only [u, g]
        ring
  rw [he, diff_sum (j+1) j 0 u, sum_eq_single_of_mem j (mem_range_succ_iff.mpr le_rfl)]
  · apply diff_end (u j) j
    intro i hi
    simp only [u, g, level_zero_of_lt hi, mul_zero]
  · intro s hs hne
    have hs' := mem_range_succ_iff.mp hs
    have hsj : s < j := by omega
    change diff j (fun i => coord n q f s * (weight n q j i * level n s q i)) 0 = 0
    rw [diff_mul, lower hq hjn hsj, mul_zero]

private lemma choose_step {A i : ℕ} (hi : i ≤ A) :
    (A.choose (i+1) : ℝ) = (A.choose i : ℝ) * ((A : ℝ)-i) / (i+1) := by
  apply (eq_div_iff (by positivity : (i : ℝ)+1 ≠ 0)).mpr
  rw [← Nat.cast_sub hi]
  exact_mod_cast Nat.choose_succ_right_eq A i

private lemma choose_both (A i : ℕ) :
    ((A+1).choose (i+1) : ℝ) = ((A : ℝ)+1) * A.choose i / (i+1) := by
  apply (eq_div_iff (by positivity : (i : ℝ)+1 ≠ 0)).mpr
  exact_mod_cast (Nat.add_one_mul_choose_eq A i).symm

private lemma choose_left {A i : ℕ} (hi : i ≤ A) :
    ((A+1).choose i : ℝ) = (A.choose i : ℝ) * (A+1) / ((A : ℝ)+1-i) := by
  have hi' : (i : ℝ) < (A : ℝ)+1 := by exact_mod_cast Nat.lt_succ_of_le hi
  apply (eq_div_iff (sub_pos.mpr hi').ne').mpr
  have he : ((A+1).choose i : ℝ) * ((A+1-i : ℕ) : ℝ) =
      (A.choose i : ℝ) * ((A+1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.choose_mul_succ_eq A i).symm
  rw [Nat.cast_sub (by omega : i ≤ A+1), Nat.cast_add, Nat.cast_one] at he
  exact he

private lemma diagonal {N : ℕ} (hj : 1 ≤ j) (hN : j+j ≤ N) :
    ((N.choose j : ℝ) - N.choose (j-1)) * (N-j).choose (j-1) =
      (N.choose (j-1) : ℝ) * (N-j).choose j := by
  cases j with
  | zero => omega
  | succ k =>
    simp only [Nat.succ_sub_one]
    rw [choose_step (A := N) (i := k) (by omega),
      choose_step (A := N-(k+1)) (i := k) (by omega),
      Nat.cast_sub (by omega : k+1 ≤ N), Nat.cast_add, Nat.cast_one]
    field_simp <;> ring

private def ratio (A n : ℕ) (a : ℝ) (i : ℕ) : ℝ :=
  (A.choose i : ℝ) / n.choose i * a^i

private lemma weight_ratio (a : ℝ) (hj : 1 ≤ j) (hjn : j ≤ n) :
    diff j (fun i => weight n q j i * radialMean n q a i) 0 =
      (((q+1)*n).choose (j-1) : ℝ) *
        diff j (ratio ((q+1)*n-j+1) n a) 0 := by
  rw [← diff_mul]
  apply diff_congr
  intro i _ _
  have hN : n ≤ (q+1)*n := Nat.le_mul_of_pos_left _ (by omega)
  have he : ((((q+1)*n-i).choose (j-1) : ℝ) * ((q+1)*n).choose i) =
      (((q+1)*n).choose (j-1) : ℝ) * ((q+1)*n-j+1).choose i := by
    have h₁ := Nat.choose_mul (n := (q+1)*n) (show i ≤ i+(j-1) by omega)
    have h₂ := Nat.choose_mul (n := (q+1)*n) (show j-1 ≤ i+(j-1) by omega)
    rw [Nat.choose_symm_of_eq_add (n := i+(j-1)) (a := i) (b := j-1) rfl,
      show i+(j-1)-i = j-1 by omega] at h₁
    rw [show i+(j-1)-(j-1) = i by omega, show (q+1)*n-(j-1) = (q+1)*n-j+1 by omega] at h₂
    rw [mul_comm]
    exact_mod_cast h₁.symm.trans h₂
  simp only [weight, radialMean, ratio, div_eq_mul_inv]
  rw [← mul_assoc, ← mul_assoc, he]
  ring

private lemma cancel_diagonal {d w c m z t x y : ℝ}
    (hw : w ≠ 0) (hc : c ≠ 0) (hm : m ≠ 0) (hz : z ≠ 0) (ht : t ≠ 0)
    (hd : d*c = w*m) (he : w*y = x*(c*((1/m)/(t/z)))) :
    x = d*(t*y)/z := by
  have hy : y = x*(c*((1/m)/(t/z))) / w :=
    (eq_div_iff hw).mpr ((mul_comm y w).trans he)
  rw [(eq_div_iff hc).mpr hd, hy]
  field_simp <;> ring

private lemma coord_general (hq : 2 ≤ q) (hj : 1 ≤ j) (hjn : j ≤ n) (a : ℝ) :
    coord n q (radialMean n q a) j =
      radialDim n q j * ((n.choose j : ℝ) *
        diff j (ratio ((q+1)*n-j+1) n a) 0) / (q*n).choose j := by
  have hnq : n ≤ q*n := Nat.le_mul_of_pos_left _ (by omega)
  have hN : j+j ≤ (q+1)*n := by rw [Nat.add_mul, one_mul]; omega
  have hc : 0 < (weight n q j j) := by
    unfold weight
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hw : 0 < (((q+1)*n).choose (j-1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hm : 0 < (((q+1)*n-j).choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hz : 0 < ((q*n).choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hjn.trans hnq))
  have ht : 0 < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjn)
  have he := (weight_ratio (q := q) a hj hjn).symm.trans
    (extract hq hjn (radialMean n q a))
  rw [level_eq_choose hjn hjn hq, Nat.choose_self, Nat.cast_one] at he
  exact cancel_diagonal hw.ne' hc.ne' hm.ne' hz.ne' ht.ne' (diagonal hj hN) he

private lemma diff_ratio_step {A i : ℕ} (hA : n+1 ≤ A) (hi : i ≤ n) :
    diff 1 (ratio A (n+1) 1) i =
      ((A : ℝ) - ((n : ℝ)+1)) / ((n : ℝ)+1) * ratio A n 1 i := by
  have hn : 0 < (n.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi)
  have hi' : (i : ℝ) < (n : ℝ)+1 := by exact_mod_cast Nat.lt_succ_of_le hi
  have hd := sub_pos.mpr hi'
  rw [diff_one]
  simp only [ratio, one_pow, mul_one]
  rw [choose_step (A := A) (i := i) (by omega), choose_both n i, choose_left hi]
  field_simp <;> ring

private lemma diff_ratio_one {B : ℕ} (hjn : j ≤ n) (hjB : j ≤ B) :
    diff j (ratio (B+n-j+1) n 1) 0 = (B.choose j : ℝ) / n.choose j := by
  induction j generalizing n with
  | zero => simp [diff, ratio]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [show B+(n+1)-(j+1)+1 = B+n-j+1 by omega, diff_succ_left]
      let c := (((B+n-j+1 : ℕ) : ℝ) - ((n : ℝ)+1)) / ((n : ℝ)+1)
      have hstep : diff j (diff 1 (ratio (B+n-j+1) (n+1) 1)) 0 =
          diff j (fun i => c * ratio (B+n-j+1) n 1 i) 0 := by
        apply diff_congr
        intro i _ hi
        exact diff_ratio_step (by omega) (by omega)
      have hc : c = ((B : ℝ)-j)/((n : ℝ)+1) := by
        unfold c
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : j ≤ B+n), Nat.cast_add]
        ring
      have hn : 0 < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      rw [hstep, diff_mul, hc, ih (n := n) (by omega) (by omega),
        choose_step (A := B) (i := j) (by omega), choose_both n j]
      field_simp <;> ring

private lemma diff_ratio_inv (q : ℕ) (hjn : j ≤ n) :
    (n.choose j : ℝ) * diff j (ratio ((q+1)*n-j+1) n (((q : ℝ)+1)⁻¹)) 0 =
      shiftedSum q n j := by
  rw [diff_explicit, mul_sum, shiftedSum]
  refine sum_congr rfl fun i hi => ?_
  have hij := mem_range_succ_iff.mp hi
  have hn : 0 < (n.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hij.trans hjn))
  have hc : (n.choose j : ℝ) * j.choose i = (n.choose i : ℝ) * (n-i).choose (j-i) := by
    exact_mod_cast Nat.choose_mul (n := n) hij
  rw [Nat.zero_add, ratio, ← mul_assoc, hc, inv_pow]
  field_simp <;> ring

end Radial

open Radial

/-- Trace of each positive radial level. -/
theorem coord_radial_one {n q j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) (hjn : j ≤ n) :
    coord n q (radialMean n q 1) j = radialDim n q j := by
  have hnq : n ≤ q*n := Nat.le_mul_of_pos_left _ (by omega)
  have ht : 0 < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjn)
  have hz : 0 < ((q*n).choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hjn.trans hnq))
  have he : ((q+1)*n-j+1) = q*n+n-j+1 := by rw [Nat.add_mul, one_mul]
  rw [coord_general hq hj hjn, he, diff_ratio_one hjn (hjn.trans hnq)]
  field_simp

/-- Coordinate of the identity pairing, in the shifted binomial form. -/
theorem coord_radial_inv {n q j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) (hjn : j ≤ n) :
    coord n q (radialMean n q (((q : ℝ)+1)⁻¹)) j =
      radialDim n q j * shiftedSum q n j / ((q*n).choose j : ℝ) := by
  rw [coord_general hq hj hjn, diff_ratio_inv q hjn]

end Virial.RandomMatching
