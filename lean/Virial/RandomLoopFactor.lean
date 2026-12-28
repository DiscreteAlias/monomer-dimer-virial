import Virial.RandomLoopGram

/-!
# Factoring the product at a fixed pair of choices

Multiplication by 1+X splits each edge factor into two one-side factors
and one correction supported on the common choices.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Loop

variable {n r : ℕ}

private def base : PowerSeries ℝ := 1 + PowerSeries.X
private def shift (r : ℕ) : PowerSeries ℝ :=
  1 - PowerSeries.C ((r : ℝ) - 1) * PowerSeries.X
private def gain (r : ℕ) : PowerSeries ℝ :=
  1 + PowerSeries.C ((r : ℝ)^2) * loopT r

private def side (f : Fin n → Fin r) (a : Fin n × Fin r) : PowerSeries ℝ :=
  if a ∈ stubGraph f then shift r else base

private theorem double_choice (r : ℕ) :
    (1 + PowerSeries.C ((1 - (r : ℝ)) * (1 - (r : ℝ))) * PowerSeries.X) * base =
      shift r * shift r * gain r := by
  have hd : shift r * (shift r)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [shift])
  have ht : loopT r = PowerSeries.X * ((shift r)⁻¹)^2 := rfl
  calc
    _ = shift r * shift r + PowerSeries.C ((r : ℝ)^2) * PowerSeries.X := by
      simp only [base, shift, map_mul, map_pow, map_sub, map_one]
      ring
    _ = shift r * shift r +
        PowerSeries.C ((r : ℝ)^2) * PowerSeries.X * (shift r * (shift r)⁻¹)^2 := by
      rw [hd, one_pow, mul_one]
    _ = _ := by rw [gain, ht]; ring

private theorem edge_factor (p : Pairing n r) (f g : Fin n → Fin r) (a : Fin n × Fin r) :
    (1 + PowerSeries.C (edgeScore p f g a) * PowerSeries.X) * base =
      side f a * side g (p a) * (if a ∈ stubOverlap p f g then gain r else 1) := by
  by_cases hf : f a.1 = a.2 <;> by_cases hg : g (p a).1 = (p a).2 <;>
    simp only [edgeScore, score, side, mem_stubGraph, mem_stubOverlap, hf, hg, and_true,
      and_false, if_true, if_false]
  · exact double_choice r
  all_goals
    simp only [shift, base, map_sub, map_one, mul_one, one_mul] <;> ring

private theorem prod_select {α : Type} [Fintype α] [DecidableEq α] (s : Finset α)
    (x y : PowerSeries ℝ) :
    (∏ a, if a ∈ s then x else y) = x^s.card * y^(Fintype.card α - s.card) := by
  let v := fun a => if a ∈ s then x else y
  have hin : (∏ a ∈ s, v a) = x^s.card := by
    rw [← prod_const]
    exact prod_congr rfl fun a ha => if_pos ha
  have hout : (∏ a ∈ univ \ s, v a) = y^(Fintype.card α - s.card) := by
    rw [← card_univ, ← card_sdiff_of_subset (subset_univ s), ← prod_const]
    exact prod_congr rfl fun a ha => if_neg (mem_sdiff.mp ha).2
  change (∏ a, v a) = _
  rw [← prod_sdiff (subset_univ s), hin, hout, mul_comm]

private theorem prod_side (f : Fin n → Fin r) :
    (∏ a, side f a) = shift r ^ n * base ^ (n*r-n) := by
  unfold side
  rw [prod_select, card_stubGraph, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private theorem factor_powers (hr : 3 ≤ r) (n t : ℕ) :
    (shift r ^ n * base ^ (n*r-n)) * (shift r ^ n * base ^ (n*r-n)) * gain r ^ t =
      loopA n r * gain r ^ t * base ^ (n*r) := by
  have hn : 2*n ≤ n*r := by
    rw [Nat.mul_comm n r]
    exact Nat.mul_le_mul_right _ (by omega)
  have he : (n*r-n) + (n*r-n) = (r-2)*n + n*r := by
    rw [Nat.sub_mul, Nat.mul_comm r n]
    omega
  have hb : base^(n*r-n) * base^(n*r-n) = base^((r-2)*n) * base^(n*r) := by
    rw [← pow_add, ← pow_add, he]
  have ha : loopA n r = shift r ^ n * shift r ^ n * base ^ ((r-2)*n) := by
    rw [← pow_add, ← two_mul]
    rfl
  calc
    _ = shift r ^ n * shift r ^ n * (base^(n*r-n) * base^(n*r-n)) * gain r ^ t := by ring
    _ = _ := by rw [hb, ha]; ring

theorem gram_eq (hr : 3 ≤ r) (p : Pairing n r) (f g : Fin n → Fin r) :
    gram p f g = loopA n r *
      (1 + PowerSeries.C ((r : ℝ)^2) * loopT r)^(stubOverlap p f g).card := by
  have hb : base ≠ 0 := by
    intro h
    have hc := congrArg PowerSeries.constantCoeff h
    simp [base] at hc
  apply mul_right_cancel₀ (pow_ne_zero (n*r) hb)
  calc
    _ = ∏ a, ((1 + PowerSeries.C (edgeScore p f g a) * PowerSeries.X) * base) := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
      rfl
    _ = ∏ a, (side f a * side g (p a) *
        (if a ∈ stubOverlap p f g then gain r else 1)) :=
      prod_congr rfl fun a _ => edge_factor p f g a
    _ = _ := by
      rw [prod_mul_distrib, prod_mul_distrib, Equiv.prod_comp p (side g),
        prod_side, prod_side, prod_select, one_pow, mul_one]
      exact factor_powers hr n (stubOverlap p f g).card

end Virial.RandomMatching.Loop
