import Virial.RandomComparison

/-! Reduction of the maximum on the full difference triangle to its first column. -/

noncomputable section
open Finset
namespace Virial.RandomMatching

def relativeAt (f g : ℕ → ℝ) (i k : ℕ) : ℝ :=
  |diff k f i / diff k g i - 1|

def errorSet (n : ℕ) (f g : ℕ → ℝ) : Set ℝ :=
  {x | ∃ i k : ℕ, 2 ≤ k ∧ i+k ≤ n ∧ x = relativeAt f g i k}

def maxError (n : ℕ) (f g : ℕ → ℝ) : ℝ := sSup (errorSet n f g)

def orderMax (n : ℕ) (a : ℕ → ℝ) : ℝ :=
  sSup {x | ∃ k : ℕ, 2 ≤ k ∧ k ≤ n ∧ x = a k}

variable {n r i k : ℕ} {f g : ℕ → ℝ}

theorem margin_pos (hr : 2 ≤ r) (hk : 2 ≤ k) (hi : i+k ≤ n)
    (hg : g = dRef n r ∨ g = uRef n r) : 0 < diff k g i := by
  have hp : 0 < ((n-i).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n-i)
  exact lt_of_lt_of_le (by have : 0 < k := by omega; positivity)
    (ref_lower hr hk hi g hg).2

theorem relativeAt_le_iff {M : ℝ} (h : 0 < diff k g i) :
    relativeAt f g i k ≤ M ↔ |diff k f i - diff k g i| ≤ M * diff k g i := by
  rw [relativeAt, div_sub_one h.ne', abs_div, abs_of_pos h, div_le_iff₀ h]

/-- One shift adds the errors at two consecutive orders, with positive margins. -/
theorem relativeAt_le_origin {M : ℝ}
    (hg : ∀ i k : ℕ, 2 ≤ k → i+k ≤ n → 0 < diff k g i)
    (hh : ∀ j : ℕ, 2 ≤ j → j ≤ n → relativeAt f g 0 j ≤ M)
    (hk : 2 ≤ k) (hi : i+k ≤ n) : relativeAt f g i k ≤ M := by
  induction i generalizing k with
  | zero => exact hh k hk (by omega)
  | succ i ih =>
    have h₁ := (relativeAt_le_iff (hg i k hk (by omega))).mp (ih hk (by omega))
    have h₂ := (relativeAt_le_iff (hg i (k+1) (by omega) (by omega))).mp
      (ih (k := k+1) (by omega) (by omega))
    rw [relativeAt_le_iff (hg _ _ hk hi)]
    have hs (p : ℕ → ℝ) : diff k p (i+1) = diff k p i + diff (k+1) p i := by
      rw [diff (k+1)]
      ring
    rw [hs f, hs g, add_sub_add_comm, mul_add]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem orderMax_attained (hn : 2 ≤ n) (a : ℕ → ℝ) :
    ∃ k, 2 ≤ k ∧ k ≤ n ∧ orderMax n a = a k ∧
      ∀ j, 2 ≤ j → j ≤ n → a j ≤ a k := by
  obtain ⟨k,hk,h⟩ := exists_max_image (Icc 2 n) a (nonempty_Icc.mpr hn)
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  have hm (j : ℕ) (hj : 2 ≤ j) (hjn : j ≤ n) := h j (mem_Icc.mpr ⟨hj,hjn⟩)
  refine ⟨k,hl,hu,?_,hm⟩
  have ht : IsGreatest {x | ∃ j : ℕ, 2 ≤ j ∧ j ≤ n ∧ x = a j} (a k) := by
    refine ⟨⟨k,hl,hu,rfl⟩, ?_⟩
    rintro _ ⟨j,hj,hjn,rfl⟩
    exact hm j hj hjn
  exact ht.csSup_eq

theorem maxError_reduction (hn : 2 ≤ n)
    (hg : ∀ i k : ℕ, 2 ≤ k → i+k ≤ n → 0 < diff k g i)
    (a : ℕ → ℝ) (ha : ∀ j : ℕ, 2 ≤ j → j ≤ n → relativeAt f g 0 j = a j) :
    maxError n f g = orderMax n a ∧
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ n ∧ IsGreatest (errorSet n f g) (relativeAt f g 0 j) := by
  obtain ⟨j,hj,hjn,hmax,h⟩ := orderMax_attained hn a
  have ht : IsGreatest (errorSet n f g) (relativeAt f g 0 j) := by
    refine ⟨⟨0,j,hj,by omega,rfl⟩, ?_⟩
    rintro _ ⟨u,v,hv,hu,rfl⟩
    apply relativeAt_le_origin hg _ hv hu
    intro l hl hln
    rw [ha l hl hln, ha j hj hjn]
    exact h l hl hln
  exact ⟨ht.csSup_eq.trans ((ha j hj hjn).trans hmax.symm),j,hj,hjn,ht⟩

def orderError (n : ℕ) (h g : ℕ → ℝ) (k : ℕ) : ℝ :=
  |coeff n h k| / coeff n g k

theorem coeff_margin_pos (hr : 2 ≤ r) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hg : g = dRef n r ∨ g = uRef n r) : 0 < coeff n g k :=
  mul_pos (by exact_mod_cast Nat.choose_pos hkn)
    (margin_pos hr hk (by omega : 0+k ≤ n) hg)

theorem relativeAt_orderError {h : ℕ → ℝ} (hkn : k ≤ n) (hg : 0 < diff k g 0)
    (he : |diff k f 0 - diff k g 0| = |diff k h 0|) :
    relativeAt f g 0 k = orderError n h g k := by
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  rw [relativeAt, div_sub_one hg.ne', abs_div, abs_of_pos hg, he,
    orderError, coeff, coeff, abs_mul, abs_of_pos hc, mul_div_mul_left _ _ hc.ne']

/-- Simultaneous exact identities for every positive matching array, including k = n. -/
theorem matching_maxima {m : ℕ → ℝ} (hn : 2 ≤ n) (hr : 2 ≤ r)
    (hm : ∀ j, j ≤ n → 0 < m j) :
    maxError n (graphSeq n r m) (dRef n r) =
      orderMax n (orderError n (residual n r m) (dRef n r)) ∧
    maxError n (virialSeq m) (uRef n r) =
      orderMax n (orderError n (residual n r m) (uRef n r)) := by
  have hr' : 0 < r := by omega
  constructor
  · refine (maxError_reduction hn (fun _ _ hk hi => margin_pos hr hk hi (Or.inl rfl))
      _ (f := graphSeq n r m) ?_).1
    intro j hj hjn
    apply relativeAt_orderError hjn (margin_pos hr hj (by omega) (Or.inl rfl))
    rw [diff_graphSeq hr' hm hj (by omega), add_sub_cancel_left]
  · refine (maxError_reduction hn (fun _ _ hk hi => margin_pos hr hk hi (Or.inr rfl))
      _ (f := virialSeq m) ?_).1
    intro j hj hjn
    apply relativeAt_orderError hjn (margin_pos hr hj (by omega) (Or.inr rfl))
    rw [diff_virialSeq hr' hm hj (by omega), sub_right_comm, sub_self, zero_sub, abs_neg]

end Virial.RandomMatching
