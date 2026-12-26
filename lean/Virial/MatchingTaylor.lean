import Virial.BranchMessage
import Virial.MatchingLimit
import Virial.PeriodQuotient
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Small-activity comparison of finite quotients

Every level of the deletion recurrence contributes one factor of the
activity to a difference of root messages. For period quotients whose short
branches lift to the same tree, averaging preserves the resulting bound.
-/

noncomputable section
namespace Virial
namespace Spectral

variable {X : Type*} {C : List X → Finset X} {n D : ℕ} {t : ℝ} {R S : List X → ℝ}

private lemma difference_step (hR : Message C t R n) (hS : Message C t S n)
    (ht : 0 < t) (hd : ∀ l, (C l).card ≤ D) (l : List X) (hl : l.length ≤ n)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ x ∈ C l, |R (x :: l) - S (x :: l)| ≤ ε) :
    |R l - S l| ≤ (t * (D : ℝ)) * ε := by
  have he : R l - S l =
      R l * S l * (t * ∑ x ∈ C l, (S (x :: l) - R (x :: l))) := by
    rw [Finset.sum_sub_distrib]
    linear_combination (S l) * hR.balance ht l hl - (R l) * hS.balance ht l hl
  obtain ⟨hr, hr'⟩ := hR.bounds l
  obtain ⟨hs, hs'⟩ := hS.bounds l
  have hp : R l * S l ≤ 1 := (mul_le_of_le_one_left hs.le hr').trans hs'
  have hb : |∑ x ∈ C l, (S (x :: l) - R (x :: l))| ≤ (D : ℝ) * ε := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _x ∈ C l, ε := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [abs_sub_comm]
        exact h x hx
      _ = ((C l).card : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd l)) hε
  rw [he, abs_mul, abs_of_pos (mul_pos hr hs), abs_mul, abs_of_pos ht, mul_assoc t]
  exact (mul_le_of_le_one_left (mul_nonneg ht.le (abs_nonneg _)) hp).trans
    (mul_le_mul_of_nonneg_left hb ht.le)

/-- Each shared level of the recurrence buys another order of agreement.
There is no smallness assumption on `t` in the inequality. -/
theorem Message.root_difference (hR : Message C t R n) (hS : Message C t S n)
    (ht : 0 < t) (hd : ∀ l, (C l).card ≤ D) :
    |R [] - S []| ≤ (t * (D : ℝ)) ^ (n + 1) := by
  have aux (k : ℕ) (l : List X) (hl : l.length + k ≤ n + 1) :
      |R l - S l| ≤ (t * (D : ℝ)) ^ k := by
    induction k generalizing l with
    | zero =>
      obtain ⟨hr, hr'⟩ := hR.bounds l
      obtain ⟨hs, hs'⟩ := hS.bounds l
      rw [pow_zero, abs_le]
      constructor <;> linarith
    | succ k ih =>
      rw [pow_succ']
      refine difference_step hR hS ht hd l (by omega) (by positivity) ?_
      intro x _
      apply ih
      rw [List.length_cons]
      omega
  exact aux (n + 1) [] (by simp)

private lemma mean_sub_bound {Y : Type*} (s : Finset Y) (hs : s.Nonempty)
    (f : Y → ℝ) (c ε : ℝ) (h : ∀ y ∈ s, |f y - c| ≤ ε) :
    |(∑ y ∈ s, f y) / (s.card : ℝ) - c| ≤ ε := by
  have hc : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have he : (∑ y ∈ s, f y) / (s.card : ℝ) - c =
      (∑ y ∈ s, (f y - c)) / (s.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ hc.ne']
  rw [he, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Comparing all pairs of root vacancies bounds the difference of the two
densities without any factor depending on the vertex counts. -/
theorem density_difference {W W' : Type*} [DecidableEq W] [DecidableEq W']
    (H : SimpleGraph W) (H' : SimpleGraph W') (s : Finset W) (s' : Finset W')
    (hs : s.Nonempty) (hs' : s'.Nonempty) {ε : ℝ}
    (h : ∀ x ∈ s, ∀ y ∈ s', |Dimer.vacancy H s x t - Dimer.vacancy H' s' y t| ≤ ε) :
    |Dimer.density H s t - Dimer.density H' s' t| ≤ ε := by
  rw [Dimer.density, Dimer.density, sub_sub_sub_cancel_left]
  refine mean_sub_bound s' hs' _ _ _ ?_
  intro y hy
  rw [abs_sub_comm]
  exact mean_sub_bound s hs _ _ _ fun x hx => h x hx y hy

end Spectral

namespace Realization

open Spectral Filter
open scoped Topology

variable {V T E : Type} [AddCommGroup T] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} [G.LocallyFinite] {p : V → E} {L : T →+ E} {apart : V → V → Prop}
  {degree sites : ℕ} {gap outer : ℝ}

/-- Period multipliers at least `2n + 6` give an explicit uniform density
comparison of order `n + 1`. The two quotient sizes may differ. -/
theorem volume_density_bound (h : Realization G p apart L degree sites gap outer)
    (r : V) {n k j : ℕ} (hk : n * 2 + 6 ≤ k) (hj : n * 2 + 6 ≤ j)
    (Q : Volume G p L k) (Q' : Volume G p L j) {t : ℝ} (ht : 0 < t) :
    |Dimer.density Q.graph Finset.univ t - Dimer.density Q'.graph Finset.univ t| ≤
      (t * (degree : ℝ)) ^ (n + 1) := by
  classical
  have hu (x y : V) : G.Adj x y → dist (p x) (p y) = 1 := (h.contact x y).mp
  have hd (l : List V) : (children G r l).card ≤ degree := by
    by_cases hv : Valid G r l
    · rw [children, if_pos hv]
      exact (Finset.card_filter_le _ _).trans_eq (h.regular (tip r l))
    · simp [children, hv]
  refine density_difference _ _ _ _ ⟨Q.π r, Finset.mem_univ _⟩
    ⟨Q'.π r, Finset.mem_univ _⟩ ?_
  intro x _ y _
  obtain ⟨φ, hφ, he, hi⟩ := h.volume_map hk Q r x
  obtain ⟨ψ, hψ, he', hi'⟩ := h.volume_map hj Q' r y
  obtain ⟨R, hR, hr⟩ := quotient_message hu r φ he hi ht
  obtain ⟨S, hS, hs⟩ := quotient_message hu r ψ he' hi' ht
  rw [hφ] at hr
  rw [hψ] at hs
  rw [← hr, ← hs]
  exact hR.root_difference hS ht hd

/-- Right-hand asymptotic form of the finite density comparison at zero. -/
theorem volume_density_isBigO (h : Realization G p apart L degree sites gap outer)
    (r : V) {n k j : ℕ} (hk : n * 2 + 6 ≤ k) (hj : n * 2 + 6 ≤ j)
    (Q : Volume G p L k) (Q' : Volume G p L j) :
    (fun t => Dimer.density Q.graph Finset.univ t - Dimer.density Q'.graph Finset.univ t)
      =O[𝓝[>] (0 : ℝ)] (fun t => t ^ (n + 1)) := by
  refine Asymptotics.IsBigO.of_bound ((degree : ℝ) ^ (n + 1)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hp _)]
  exact (h.volume_density_bound r hk hj Q Q' hp).trans_eq (by rw [mul_pow, mul_comm])

end Realization
end Virial
