import Virial.RandomNoiseSampling

/-! Exact probabilities that a set of labelled edges avoids deletion.
The estimates include the integer rounding of the deletion count. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r t M : ℕ} {a : ℝ}

def safe (s : EdgeSet n r) : Set (EdgeSet n r) := {D | Disjoint D s}

def chance (M t j : ℕ) : ℝ := ((M-j).choose t:ℝ) / M.choose t

theorem safe_probability (ht : t ≤ n*r) (s : EdgeSet n r) :
    eventMass (deletions n r t ht) (safe s) = chance (n*r) t s.card := by
  let Q := (univ : Finset (Stub n r)).powersetCard t
  have he : Q.filter (· ∈ safe s) = (univ \ s).powersetCard t := by
    ext D
    simp only [Q,mem_filter,safe,Set.mem_setOf_eq,mem_powersetCard,subset_univ,true_and]
    rw [subset_sdiff, and_iff_right (subset_univ D),and_comm]
  have hx : eventMass (deletions n r t ht) (safe s) =
      ∑ D ∈ Q.filter (· ∈ safe s), (Q.card : ℝ)⁻¹ := by
    rw [eventMass,tsum_fintype]
    have hQ : Q = univ.filter (· ∈ Q) := by ext; simp
    conv_rhs => lhs; rw [hQ]
    rw [filter_filter,sum_filter]
    refine sum_congr rfl fun D _ => ?_
    by_cases h : D ∈ safe s <;> by_cases hd : D ∈ Q <;>
      simp only [deletions,uniform,Set.indicator,show univ.powersetCard t = Q from rfl] <;>
      split_ifs <;> simp_all
  rw [hx,he,sum_const,nsmul_eq_mul,card_powersetCard,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  unfold Q
  rw [card_powersetCard,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,chance,
    div_eq_mul_inv]

theorem choose_step (m t : ℕ) :
    ((m:ℝ)+1)*m.choose t = ((m:ℝ)+1-t)*(m+1).choose t := by
  cases t with
  | zero => simp
  | succ t =>
    have h : ((m:ℝ)+1)*m.choose t = ((m+1).choose (t+1):ℝ)*(t+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m t
    rw [Nat.choose_succ_succ, Nat.cast_add] at h
    rw [Nat.choose_succ_succ,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    linarith

theorem chance_step {j : ℕ} (hj : j < M) :
    ((M:ℝ)-j)*chance M t (j+1) = ((M:ℝ)-j-t)*chance M t j := by
  let m := M-(j+1)
  have h : (M:ℝ)-j = (m:ℝ)+1 := by
    rw [← Nat.cast_sub hj.le]
    exact_mod_cast (show M-j = m+1 by unfold m; omega)
  rw [h,chance,chance,show M-j = m+1 by unfold m; omega,← mul_div_assoc,
    ← mul_div_assoc,choose_step m t]

theorem chance_bounds (M t j : ℕ) : 0 ≤ chance M t j ∧ chance M t j ≤ 1 := by
  unfold chance
  exact ⟨by positivity,div_le_one_of_le₀
    (Nat.cast_le.mpr (Nat.choose_le_choose t (Nat.sub_le _ _))) (Nat.cast_nonneg _)⟩

theorem retention_error (n r : ℕ) (hu : a ≤ 1) :
    0 ≤ (1-a)*((n*r:ℕ):ℝ) - removed n r a ∧
      (1-a)*((n*r:ℕ):ℝ) - removed n r a ≤ 1 := by
  have hx : 0 ≤ (1-a)*((n*r:ℕ):ℝ) := mul_nonneg (sub_nonneg.mpr hu) (Nat.cast_nonneg _)
  exact ⟨sub_nonneg.mpr (Nat.floor_le hx), by
    unfold removed; linarith [Nat.lt_floor_add_one ((1-a)*((n*r:ℕ):ℝ))]⟩

theorem chance_error (ha : 0 ≤ a) (hu : a ≤ 1) (hr : 3 ≤ r) (hn : 4 ≤ n)
    {j : ℕ} (hj : j ≤ 4) :
    |chance (n*r) (removed n r a) j - a^j| ≤ j * (5/(n:ℝ)) := by
  let t := removed n r a
  let M := n*r
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hm : 3*(n:ℝ) ≤ M := by exact_mod_cast (show 3*n ≤ M by unfold M; rw [mul_comm]; exact Nat.mul_le_mul_left n hr)
  induction j with
  | zero =>
    have hv : 0 < ((M.choose t):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (removed_le n r ha))
    change |chance M t 0 - _| ≤ _
    simp [chance,div_self hv.ne']
  | succ j ih =>
    have hj' : (j:ℝ) ≤ 4 := by exact_mod_cast (by omega : j ≤ 4)
    have hd : (n:ℝ) ≤ (M:ℝ)-j := by linarith
    have hv := hn₀.trans_le hd
    have he := chance_step (t := t) (show j < M by exact_mod_cast (sub_pos.mp hv))
    have hz : |chance M t (j+1) - chance M t j*a| ≤ 5/(n:ℝ) := by
      have hb := chance_bounds M t j
      have h₀ : 0 ≤ (1-a)*(M:ℝ)-t := (retention_error n r hu).1
      have h₁ : (1-a)*(M:ℝ)-t ≤ 1 := (retention_error n r hu).2
      have h₂ : |(M:ℝ)-j-t-((M:ℝ)-j)*a| ≤ 5 := by
        rw [abs_le]; constructor <;> nlinarith
      have h₃ := mul_le_mul h₂ hb.2 hb.1 (by norm_num)
      rw [← abs_of_nonneg hb.1,← abs_mul,mul_one] at h₃
      apply le_trans _ (div_le_div_of_nonneg_left (by norm_num) hn₀ hd)
      rw [le_div_iff₀ hv,← abs_of_pos hv,← abs_mul]
      refine le_trans (le_of_eq ?_) h₃
      congr 1
      linarith
    change |chance M t (j+1) - a^(j+1)| ≤ _
    rw [pow_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm ((j:ℝ)*(5/n))]
    refine (abs_sub_le _ (chance M t j*a) _).trans (add_le_add hz ?_)
    rw [← sub_mul,abs_mul,abs_of_nonneg ha]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (ih (by omega))

end Virial.RandomMatching.Inverse.Noise
