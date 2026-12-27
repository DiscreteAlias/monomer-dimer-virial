import Virial.RandomBlocks

/-!
Finite-sample moment comparisons. A first moment is enough for
each fixed block of the logarithm.
-/

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching

theorem fraction_of_mean {n r : ℕ} (hrn : r ≤ n) (f : Adj n → ℝ)
    {C M δ : ℝ} (hM : 0 < M) (hδ : C < δ * M)
    (hn : ∀ A, 0 ≤ f A) (h : ∑ A ∈ graphs n r, f A ≤ (graphs n r).card * C) :
    1 - δ < fraction n r (fun A => f A ≤ M) := by
  let P : Adj n → Prop := fun A => f A ≤ M
  have hcard : (0:ℝ) < (graphs n r).card :=
    by exact_mod_cast card_pos.mpr (graphs_nonempty hrn)
  have hb : (graphs n r).card * M ≤
      (∑ A ∈ graphs n r, f A) + ((graphs n r).filter P).card * M := by
    calc
      _ = ∑ _ ∈ graphs n r, M := by simp
      _ ≤ ∑ A ∈ graphs n r, (f A + if P A then M else 0) := by
        refine sum_le_sum fun A _ => ?_
        by_cases he : P A
        · rw [if_pos he]; exact le_add_of_nonneg_left (hn A)
        · rw [if_neg he, add_zero]; exact (lt_of_not_ge he).le
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp
  change 1 - δ < fraction n r P
  rw [fraction, lt_div_iff₀ hcard]
  apply (mul_lt_mul_iff_left₀ hM).mp
  linarith only [hb, h, mul_lt_mul_of_pos_left hδ hcard]

theorem abs_sum_of_squares {α : Type} (s : Finset α) (x : α → ℝ) {a : ℝ}
    (ha : 0 < a) (h : ∑ u ∈ s, (x u)^2 ≤ s.card * a^2) :
    ∑ u ∈ s, |x u| ≤ s.card * a := by
  have haux : 2 * a * (∑ u ∈ s, |x u|) ≤ (∑ u ∈ s, (x u)^2) + s.card * a^2 := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    nlinarith [sq_nonneg (|x u| - a), sq_abs (x u)]
  apply (mul_le_mul_iff_right₀ ha).mp
  linarith only [haux, h]

/-- A summable coefficient bound for fixed blocks, with the large-n
threshold allowed to depend on j. -/
def LogMoments (r : ℕ) (S : ℝ) : Prop :=
  ∃ c : ℕ → ℝ, (∀ j, 0 ≤ c j) ∧ Summable c ∧
    ∀ j, ∀ᶠ n : ℕ in atTop,
      ∑ A ∈ graphs n r, S^j * |coeff n (logError r A) j| ≤
        (graphs n r).card * c j

theorem fixedBlocks_of_moments {r : ℕ} {S : ℝ} (hs : 0 ≤ S) (h : LogMoments r S) :
    FixedBlocks r S := by
  obtain ⟨c, hc, hsum, h⟩ := h
  let C := ∑' j, c j
  have hp : 0 ≤ C := tsum_nonneg hc
  intro δ hd
  let M := C / δ + 1
  have hm : 0 < M := by unfold M; positivity
  have hδ : C < δ * M := by unfold M; rw [mul_add, mul_div_cancel₀ _ hd.ne']; linarith
  refine ⟨M, hm.le, fun m => ?_⟩
  have hb : ∀ᶠ n : ℕ in atTop, ∀ j ∈ range (m+1),
      ∑ A ∈ graphs n r, S^j * |coeff n (logError r A) j| ≤
        (graphs n r).card * c j :=
    (eventually_all_finset _).mpr fun j _ => h j
  filter_upwards [hb, eventually_ge_atTop r] with n hn hrn
  refine fraction_of_mean hrn _ hm hδ (fun A => ?_) ?_
  · unfold logBlock
    exact sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hs _) (abs_nonneg _)
  · unfold logBlock
    rw [sum_comm]
    refine (sum_le_sum hn).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun j _ => hc j)) (by positivity)

end Virial.RandomMatching
