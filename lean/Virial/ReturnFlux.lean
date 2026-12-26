import Virial.ReturnDisk
import Virial.PathOperatorBound
import Virial.PathOperatorParity
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Outgoing flux on the actual infinite path tree

Summing the column equation on two successive frontiers and using the
global square norm rules out flux coming in from infinity.
-/

noncomputable section
open Filter Virial.Spectral
open scoped ComplexConjugate Topology
namespace Virial.FirstReturn

variable {V : Type*} [DecidableEq V] {C : List V → Finset V}
  {z : ℂ} {u : TreeSpace V}

def prior (C : List V → Finset V) (u : TreeSpace V) (l : List V) :=
  root V l + parentTerm C u l

@[simp] theorem prior_nil : prior C u [] = 1 := by simp [prior, root, parentTerm]

theorem prior_child {l : List V} {x : V} (hx : x ∈ C l) :
    prior C u (x::l) = u l := by simp [prior, root, parentTerm, hx]

structure Solution (C : List V → Finset V) (z : ℂ) (u : TreeSpace V) : Prop where
  upper : 0 < z.im
  eqn : ∀ l, z*u l = prior C u l + ∑ x ∈ C l, u (x::l)

theorem solution {A : TreeSpace V →L[ℂ] TreeSpace V} (hs : IsSelfAdjoint A)
    (ha : ∀ f l, A f l = parentTerm C f l + ∑ x ∈ C l, f (x::l)) (hz : 0 < z.im) :
    Solution C z (resolvent A z (root V)) := by
  refine ⟨hz, fun l => ?_⟩
  have h := (root_resolvent_iff hs hz.ne' _).mp rfl l
  rw [ha] at h
  unfold prior
  linear_combination h

namespace Solution

variable (h : Solution C z u)
include h

def current (C : List V → Finset V) (u : TreeSpace V) (l : List V) :=
  flow (u l) (prior C u l)

theorem conservation (l : List V) :
    current C u l = z.im * ‖u l‖^2 + ∑ x ∈ C l, current C u (x::l) := by
  have ht := flow_balance z (u l) (prior C u l) (-(∑ x ∈ C l, u (x::l)))
    (by rw [h.eqn, sub_neg_eq_add])
  unfold current
  rw [ht]
  congr 1
  calc
    _ = ∑ x ∈ C l, -flow (u l) (u (x::l)) := by
      simp only [flow, neg_mul, Complex.neg_im, Finset.sum_mul, Complex.im_sum,
        Finset.sum_neg_distrib]
    _ = _ := Finset.sum_congr rfl fun x hx => by rw [prior_child hx, flow_swap, neg_neg]

private theorem summed (s : Finset (List V)) :
    ∑ l ∈ s, current C u l =
      z.im * (∑ l ∈ s, ‖u l‖^2) + ∑ l ∈ nextSet C s, current C u l := by
  rw [sum_nextSet, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => h.conservation l

private theorem lower {D : ℕ} (hd : ∀ l, (C l).card ≤ D) (s : Finset (List V)) :
    -(∑ l ∈ s, current C u l) ≤
      ((D : ℝ) + 1) * ((∑ l ∈ s, ‖u l‖^2) + ∑ l ∈ nextSet C s, ‖u l‖^2) := by
  rw [sum_nextSet, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro l _
  have hx : -(∑ x ∈ C l, current C u (x::l)) ≤
      ∑ x ∈ C l, (‖u l‖^2 + ‖u (x::l)‖^2) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro x hx
    rw [current, prior_child hx, flow]
    refine (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans ?_)
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖u l‖ - ‖u (x::l)‖)]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hx
  rw [h.conservation]
  have he := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr (hd l)) (sq_nonneg ‖u l‖)
  have hp := Finset.sum_nonneg (s := C l) (fun x _ => sq_nonneg ‖u (x::l)‖)
  linarith only [hx, he, mul_nonneg h.upper.le (sq_nonneg ‖u l‖),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hp, sq_nonneg ‖u l‖]

/-- Nonnegative flux at every edge, including arbitrarily deep descendants. -/
theorem nonneg {D : ℕ} (hd : ∀ l, (C l).card ≤ D) (l : List V) :
    0 ≤ current C u l := by
  let d : ℝ := D+1
  let q := d/(d + z.im)
  have hd0 : 0 < d := by unfold d; positivity
  have hp := h.upper
  have hd1 : 0 < d + z.im := by positivity
  have hq : 0 ≤ q := (div_pos hd0 hd1).le
  have hq' : q < 1 := (div_lt_one hd1).mpr (by linarith)
  have hb (k : ℕ) (s : Finset (List V)) :
      -(∑ l ∈ s, current C u l) ≤ q^k * (d * (‖u‖^2 + ‖u‖^2)) := by
    induction k generalizing s with
    | zero =>
      rw [pow_zero, one_mul]
      exact (h.lower hd s).trans (mul_le_mul_of_nonneg_left
        (add_le_add (tree_sum_sq u _) (tree_sum_sq u _)) hd0.le)
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (nextSet C (nextSet C s))) hq)
      rw [show q = d / (d + z.im) from rfl, div_mul_eq_mul_div]
      apply (le_div_iff₀ hd1).mpr
      have ha : -(∑ l ∈ s, current C u l) ≤ d * ((∑ l ∈ s, ‖u l‖^2) +
          ∑ l ∈ nextSet C s, ‖u l‖^2) := h.lower hd s
      linarith only [mul_le_mul_of_nonneg_left ha hp.le,
        congrArg (d * ·) (h.summed s), congrArg (d * ·) (h.summed (nextSet C s))]
  have ht : Tendsto (fun k : ℕ => q^k * (d * (‖u‖^2 + ‖u‖^2))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const (d * (‖u‖^2 + ‖u‖^2))
  simpa using ge_of_tendsto ht (Eventually.of_forall fun k => hb k {l})

theorem terminal {D : ℕ} (hd : ∀ l, (C l).card ≤ D) (l : List V) (p : ℂ) :
    Cover (u l) (prior C u l) 0 p (atom z.im 0 (-p)) := by
  apply Cover.terminal h.upper
  change _ ≤ current C u l
  rw [h.conservation]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => h.nonneg hd _)

end Solution
end Virial.FirstReturn
