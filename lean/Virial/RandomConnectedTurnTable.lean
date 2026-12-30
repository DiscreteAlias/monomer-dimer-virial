import Virial.RandomConnectedIdealGrowth

/-!
# A finite test for individual mask rows, with no walk hypotheses
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

variable {n : ℕ} {B : Mask n 67} {h : Bool} {δ : ℝ}

def table (B : Mask n 67) (x : Port n) (i : Label) :=
  average B (fun s => atom i s.2) (sector B x)

def target (h : Bool) (s : Bool) (a i : Label) :=
  idealStep (witness h) (!s) (atom i) a

/-- The comparisons use only class sizes and a single turn at each port. -/
structure Accurate (B : Mask n 67) (h : Bool) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  frequencies : ∀ i, |Noise.pop B.right i * pivotMass n - pi0 i| ≤ δ
  turns : ∀ x i, |table B x i - target h x.1 (shade B x) i| ≤ δ

theorem decompose (f : Label → ℝ) (i : Label) :
    ∑ j, atom j i * f j = f i := by simp [atom,ite_mul]

theorem actual_table (B : Mask n 67) (x : Port n) (f : Sector 67 → ℝ) :
    average B f (sector B x) =
      ∑ i, table B x i * f (!x.1,i) := by
  simp only [table,average,sum_mul]
  rw [sum_comm (s := (univ : Finset Label))]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z ∈ row B (sector B x)
  · have hs : z.1 ≠ x.1 := (mem_filter.mp hz).2.1
    have he : z.1 = !x.1 := by revert hs; cases z.1 <;> cases x.1 <;> decide
    have hp (c : Bool) : sector B (turn z c) = (!x.1,shade B (turn z c)) :=
      Prod.ext he rfl
    simp only [hp,mul_assoc,div_mul_eq_mul_div,add_mul,← mul_sum,← sum_div,sum_add_distrib]
    rw [decompose (fun i => f (!x.1,i)),decompose (fun i => f (!x.1,i))]
  simp [hz]

theorem target_table (G : Layout) (s : Bool) (f : Label → ℝ) (i : Label) :
    idealStep G s f i = ∑ j, idealStep G s (atom j) i * f j := by
  have poolEq (a : Label → ℝ) := (ideal_rows G s a).1
  have edgeEq (a : Label → ℝ) := (ideal_rows G s a).2
  refine Fin.cases ?_ (fun e => ?_) i
  · simp only [poolEq,baseMean,keptMean,add_mul,mul_assoc,
      div_mul_eq_mul_div,sum_mul,sum_add_distrib,← mul_sum,← sum_div]
    rw [sum_comm (s := (univ : Finset Label))]
    simp only [decompose]
  simp only [edgeEq,branch,liftRow,gather,add_mul,sub_mul,mul_assoc,
    sum_mul,sum_add_distrib,← mul_sum,sum_sub_distrib]
  rw [sum_comm (s := (univ : Finset Label))]
  simp only [decompose]

theorem one_turn (ha : Accurate B h δ) (x : Port n) (f : Sector 67 → ℝ)
    (hf : ∀ a, |f a| ≤ 42) :
    |average B f (sector B x) -
      idealStep (witness h) (!x.1) (fun i => f (!x.1,i)) (shade B x)| ≤ 67*(δ*42) := by
  rw [actual_table,target_table,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => ?_)).trans
    (show (∑ _ : Label, δ*42) ≤ 67*(δ*42) by simp [Label]))
  rw [← sub_mul,abs_mul]
  exact mul_le_mul (ha.turns x i) (hf _) (abs_nonneg _) ha.nonneg

end Window
end Virial.RandomMatching.Connected
