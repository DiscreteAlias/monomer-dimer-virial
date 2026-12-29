import Virial.RandomNoiseKernel

/-! Compare a prescription under a uniform block matching with independent
sampling of each target stub. The error is relative, even for sparse words. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Stein Forcing
variable {n r d k : ℕ} {u v : Stub n r → Fin d} {P : Law (Pairing n r)}
  {s : EdgeSet n r} {A w : ℝ}

def pop (v : Stub n r → Fin d) (j : Fin d) : ℝ :=
  ((univ.filter fun y => v y = j).card : ℝ)

def edge (u v : Stub n r → Fin d) (x y : Stub n r) : ℝ :=
  if u x = v y then (pop v (v y))⁻¹ else 0

def independent (u v : Stub n r → Fin d) (p : Pairing n r) (s : EdgeSet n r) :=
  ∏ x ∈ s, edge u v x (p x)

theorem pop_pos (v : Stub n r → Fin d) (y : Stub n r) : 0 < pop v (v y) := by
  unfold pop
  exact_mod_cast card_pos.mpr (show (univ.filter fun z => v z = v y).Nonempty from
    ⟨y,by simp⟩)

theorem edge_small (u : Stub n r → Fin d) (hv : large v A) (hA : 0 ≤ A) (hn : 0 < n)
    (x y : Stub n r) : 0 ≤ edge u v x y ∧ edge u v x y ≤ A/n := by
  have hpos := pop_pos v y
  have hy : 2*(n:ℝ) ≤ A*pop v (v y) := hv y
  unfold edge
  split
  · refine ⟨by positivity,?_⟩
    rw [← one_div,div_le_div_iff₀ hpos (by positivity)]
    linarith
  · exact ⟨le_rfl,by positivity⟩

theorem product_weight (hA : 0 ≤ A) (hn : 0 < n)
    (hw : ∀ p, P.mass p = if ∀ x, v (p x) = u x then w else 0)
    (hv : large v A) (p : Pairing n r) (hp : ∀ x, v (p x) = u x)
    (hk : s.card ≤ k) (ha : A*k ≤ (n:ℝ)) (hf : factor n k A ≤ 1) :
    (1 - s.card*((A/n)*k)) * Lift.weight P p s ≤ independent u v p s ∧
      independent u v p s ≤ Lift.weight P p s := by
  induction s using Finset.induction_on with
  | empty => simp [independent,Lift.weight,prob,expectation,word_fits_iff,Lift.total]
  | @insert x s hx ih =>
    rw [card_insert_of_notMem hx] at hk ⊢
    obtain ⟨hl,hu⟩ := ih (by omega)
    have hb := pop_pos v (p x)
    have hs : A*s.card ≤ (n:ℝ) :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show s.card ≤ k by omega)) hA).trans ha
    have hh := free_large hA hs hv x p
    have ht : 0 < ((free v p s x).card:ℝ) := by
      by_contra! h
      have hnp : 0 < (n:ℝ) := by positivity
      linarith [mul_nonpos_of_nonneg_of_nonpos hA h]
    have h₁ : (free v p s x).card ≤ (pop v (v (p x)):ℝ) := by
      exact Nat.cast_le.mpr (card_le_card sdiff_subset)
    have h₂ : pop v (v (p x)) ≤ ((free v p s x).card:ℝ) + k := by
      have e := free_diff p v x ∅ s
      rw [empty_union] at e
      have e' : pop v (v (p x)) = (free v p ∅ x).card := by simp [free,pop]
      exact e'.le.trans (e.trans (add_le_add le_rfl (Nat.cast_le.mpr (by omega))))
    have hw' : pop v (v (p x)) * independent u v p (insert x s) = independent u v p s := by
      rw [independent,prod_insert hx,edge,if_pos (hp x).symm,← mul_assoc,mul_inv_cancel₀ hb.ne',
        one_mul,independent]
    have he := Lift.weight_step hw hp hx
    have hn' : 0 < (n:ℝ) := by positivity
    have hu' : (k:ℝ) ≤ pop v (v (p x)) * (A/n*k) := by
      rw [← mul_assoc,← mul_div_assoc]
      apply le_mul_of_one_le_left (by positivity)
      rw [le_div_iff₀ hn',one_mul,mul_comm]
      exact hh.trans (mul_le_mul_of_nonneg_left h₁ hA)
    have hz : 0 ≤ A/n*k := by positivity
    have hs' : s.card * (A/n*k) ≤ (1:ℝ) :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show s.card ≤ k by omega)) hz).trans hf
    have hnn : 0 ≤ Lift.weight P p (insert x s) := Lift.nonneg _ _
    constructor
    · rw [Nat.cast_add,Nat.cast_one]
      apply step_ineq hb (Nat.cast_nonneg _) (Nat.cast_nonneg _) hz hu' h₂ hs' hnn
      rwa [hw',he]
    · apply le_of_mul_le_mul_left _ hb
      rw [hw']
      exact hu.trans (he.symm.le.trans (mul_le_mul_of_nonneg_right h₁ hnn))

end Virial.RandomMatching.Inverse.Noise
