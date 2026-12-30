import Virial.RandomConnectedExponent

/-!
# Projecting out the retained average and the rematched pool
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

abbrev Label := Fin 67

def pack (c : ℝ) (f : E → ℝ) : Label → ℝ := Fin.cases c f

@[simp] theorem pack_zero (c : ℝ) (f : E → ℝ) : pack c f 0 = c := rfl
@[simp] theorem pack_edge (c : ℝ) (f : E → ℝ) (i : E) : pack c f i.succ = f i := by
  simp [pack]

def keptMean (f : Label → ℝ) := (∑ i : E, f i.succ)/66
def baseMean (f : Label → ℝ) := retention*keptMean f + (1-retention)*f 0
def diff (f : Label → ℝ) (e : E) := f e.succ - keptMean f
def atom (i j : Label) : ℝ := if j = i then 1 else 0
def table {n : ℕ} (B : Mask n 67) (x : Port n) (i : Label) :=
  average B (fun s => atom i s.2) (sector B x)

def pi0 (i : Label) := baseMean (atom i)
def initial (i j : Label) := atom i j - pi0 i

theorem sum_diff (f : Label → ℝ) : ∑ e, diff f e = 0 := by
  simp [diff,keptMean,sum_sub_distrib,E]
  ring

theorem pi_values : pi0 0 = 1-retention ∧ ∀ i : E, pi0 i.succ = retention/66 := by
  constructor
  · simp [pi0,baseMean,keptMean,atom]
  intro i
  simp [pi0,baseMean,keptMean,atom,Ne.symm (Fin.succ_ne_zero i)]
  ring

theorem start_small (i j : Label) : |initial i j| ≤ 1 := by
  have h : 0 ≤ pi0 i ∧ pi0 i ≤ 1 := by
    refine Fin.cases ?_ (fun e => ?_) i
    · rw [pi_values.1]; norm_num [retention]
    rw [pi_values.2]; norm_num [retention]
  unfold initial atom
  split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem seed_small (i : Label) : size (diff (atom i)) ≤ 1 := by
  have ha (e : E) : (atom i e.succ)^2 = atom i e.succ := by
    unfold atom; split <;> norm_num
  have hs : ∑ e : E, atom i e.succ ≤ 1 := by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [atom]
  let c := keptMean (atom i)
  have he : size (diff (atom i)) =
      (∑ e : E, atom i e.succ) - 2*c*(∑ e : E, atom i e.succ) + ∑ _ : E, c^2 := by
    simp only [size,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    change (atom i e.succ - c)^2 = _
    nlinarith only [ha e]
  rw [he,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  unfold c keptMean
  nlinarith only [hs,sq_nonneg (∑ e : E, atom i e.succ)]

def idealStep (G : Layout) (s : Bool) (f : Label → ℝ) (i : Label) :=
  baseMean f + pack 0 (fun e => retention/2 * branch G s (diff f) e) i

theorem branch_shift (G : Layout) (s : Bool) (f : E → ℝ) (c : ℝ) (e : E) :
    branch G s (fun i => f i - c) e = branch G s f e - 2*c := by
  simp [branch,liftRow,gather,sum_sub_distrib,F]
  ring

theorem ideal_rows (G : Layout) (s : Bool) (f : Label → ℝ) :
    idealStep G s f 0 = baseMean f ∧
      ∀ e : E, idealStep G s f e.succ =
        retention/2 * branch G s (fun i => f i.succ) e + (1-retention)*f 0 := by
  constructor
  · simp [idealStep]
  intro e
  rw [idealStep,pack_edge,show diff f = (fun i : E => f i.succ - keptMean f) from rfl,branch_shift,baseMean]
  ring

end Window
end Virial.RandomMatching.Connected
