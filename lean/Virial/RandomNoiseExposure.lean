import Virial.RandomNoiseSites
import Virial.RandomNoiseWeight

/-! Finite estimates for the deletion mask on one side. A mark can be read
at a right stub by transporting it through the inverse pairing. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r d : ℕ} {u : Stub n r → Fin d} {a z : ℝ}

theorem zero_ne_next (i : Fin d) : (0 : Fin (d+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm

def incidence (u : Stub n r → Fin d) (i j : Fin d) : ℝ := (jointGroup u i j).card

def markLabel (u : Stub n r → Fin d) (σ : Pairing n r) (D : EdgeSet n r) (x : Stub n r) :
    Fin (d+1) := if σ x ∈ D then 0 else (u x).succ

structure Accurate (u : Stub n r → Fin d) (σ : Pairing n r) (D : EdgeSet n r)
    (a z : ℝ) : Prop where
  singles : ∀ i : Fin d, |pop (markLabel u σ D) i.succ - a * pop u i| ≤ z
  pairs : ∀ i j : Fin d, |incidence (markLabel u σ D) i.succ j.succ - a^2 * incidence u i j| ≤ z

theorem port_error (u : Stub n r → Fin d) (σ : Pairing n r) (D : EdgeSet n r)
    (a : ℝ) (i : Fin d) :
    deviation (group u i) (markedPort σ) a D = pop (markLabel u σ D) i.succ - a * pop u i := by
  have he : (group u i).filter (fun x => Disjoint D (markedPort σ x)) =
      group (markLabel u σ D) i.succ := by
    ext x
    by_cases h : σ x ∈ D <;> simp [group,markedPort,markLabel,zero_ne_next,h]
  rw [deviation]
  simp only [fluct,bit,show ∀ x, (markedPort σ x).card = 1 by intro; simp [markedPort],
    pow_one,sum_sub_distrib,← sum_filter,he,sum_const,nsmul_eq_mul,mul_one]
  rw [mul_comm a]
  rfl

theorem turn_error (u : Stub n r → Fin d) (σ : Pairing n r) (D : EdgeSet n r)
    (a : ℝ) (i j : Fin d) :
    deviation (jointGroup u i j) (markedTurn σ) a D =
      incidence (markLabel u σ D) i.succ j.succ - a^2 * incidence u i j := by
  have he : (jointGroup u i j).filter (fun x => Disjoint D (markedTurn σ x)) =
      jointGroup (markLabel u σ D) i.succ j.succ := by
    ext x
    by_cases h : σ (enter x) ∈ D <;> by_cases g : σ (leave x) ∈ D <;>
      simp [jointGroup,markedTurn,markLabel,zero_ne_next,h,g]
  rw [deviation]
  have hc (x) : (markedTurn σ x).card = 2 := by simp [markedTurn,enter_ne x]
  simp only [fluct,bit,hc,sum_sub_distrib,← sum_filter,he,sum_const,nsmul_eq_mul,mul_one]
  rw [mul_comm (a^2)]
  rfl

theorem union_bound {Y X : Type} [Fintype Y] [Fintype X] (P : Law X)
    (E : Y → Set X) {b : ℝ} (h : ∀ i, eventMass P (E i) ≤ b) :
    eventMass P {x | ∃ i, x ∈ E i} ≤ Fintype.card Y * b := by
  have hh : ∑ i, eventMass P (E i) ≤ Fintype.card Y * b := by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => h i)
  refine le_trans ?_ hh
  simp only [eventMass,tsum_fintype]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have hn (i) (_ : i ∈ univ) : 0 ≤ (E i).indicator P.mass x := by
    by_cases he : x ∈ E i <;> simp [Set.indicator,he,P.nonneg]
  by_cases hx : x ∈ {x | ∃ i, x ∈ E i}
  · rw [Set.indicator_of_mem hx]
    obtain ⟨i,hi⟩ := hx
    exact (Set.indicator_of_mem hi P.mass).symm.le.trans (single_le_sum hn (mem_univ _))
  · rw [Set.indicator_of_notMem hx]; exact sum_nonneg hn

theorem accuracy (ha : 0 ≤ a) (hu : a ≤ 1) (hr : 3 ≤ r) (hn : 4 ≤ n) (hz : 0 < z)
    (ht : separated u) (σ : Pairing n r) :
    eventMass (marks n r ha) {D | ¬Accurate u σ D a z} ≤
      ((d:ℝ)+d*d)*(41*n/z^2) := by
  let site := fun i => {D | z < |deviation (group u i) (markedPort σ) a D|}
  let turn := fun p : Fin d × Fin d => {D |
    z < |deviation (jointGroup u p.1 p.2) (markedTurn σ) a D|}
  have h₁ := union_bound (marks n r ha) site (fun i => deviation_probability ha hu hr hn
    (by norm_num : (0:ℝ) ≤ 1) (site_family ht (by omega) σ i) hz)
  have h₂ := union_bound (marks n r ha) turn (fun p => deviation_probability ha hu hr hn
    (by norm_num : (0:ℝ) ≤ 1) (turn_family ht (by omega) σ p.1 p.2) hz)
  refine (error_union _ ?_).trans ((add_le_add h₁ h₂).trans_eq ?_)
  · intro D hd
    by_contra h
    apply hd
    constructor
    · intro i
      rw [← port_error]
      exact le_of_not_gt fun hh => h (Or.inl ⟨i,hh⟩)
    intro i j
    rw [← turn_error]
    exact le_of_not_gt fun hh => h (Or.inr ⟨(i,j),hh⟩)
  · simp only [Fintype.card_fin,Fintype.card_prod,Nat.cast_mul,one_pow,mul_one,add_mul]

end Virial.RandomMatching.Inverse.Noise
