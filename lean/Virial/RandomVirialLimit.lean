import Virial.RandomMeanInverse
import Virial.RandomMaximum
import Virial.RandomColumnIdentity

/-! Explicit cycle centering in the pairing model, with edge length as index. -/
noncomputable section
open Finset
open PowerSeries (C X derivative constantCoeff)
namespace Virial.RandomMatching

variable {r : ℕ}

private theorem center_differential (hr : 3 ≤ r) :
    (1 - C (((r:ℝ)-1)^2) * X^2) * (X * derivative ℝ (PowerSeries.mk (center r))) =
      C (((r:ℝ)-1)^2) * X^2 := by
  let F : PowerSeries ℝ := PowerSeries.mk (occSeries r)
  have hf : constantCoeff F = 1 := by simp only [F,PowerSeries.constantCoeff_mk,occSeries_zero hr]
  have hn : F ≠ 0 := by intro h; simp [h] at hf
  have ht : derivative ℝ (PowerSeries.mk (center r)) * F = derivative ℝ F := logAt_deriv hf
  apply mul_right_cancel₀ hn
  rw [mul_assoc, mul_assoc X, ht]
  have h : (1 - C (((r:ℝ)-1)^2) * X^2) * derivative ℝ F =
      C (((r:ℝ)-1)^2) * X * F := occSeries_differential hr
  rw [mul_left_comm _ X, h]
  ring

private theorem center_weight (r j : ℕ) :
    PowerSeries.coeff j (X * derivative ℝ (PowerSeries.mk (center r))) = center r j * j := by
  cases j with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ j =>
    rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,PowerSeries.coeff_mk,Nat.cast_succ]

theorem center_step (hr : 3 ≤ r) (k : ℕ) :
    center r (k+2) * ((k:ℝ)+2) =
      ((r:ℝ)-1)^2 * (center r k * k + if k = 0 then 1 else 0) := by
  have h := congrArg (PowerSeries.coeff (k+2)) (center_differential hr)
  rw [sub_mul,one_mul,mul_assoc,map_sub,PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul',if_pos (by omega : 2 ≤ k+2),Nat.add_sub_cancel,
    center_weight,center_weight,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow] at h
  by_cases hk : k = 0
  · subst k
    norm_num at h ⊢
    linarith
  · rw [if_neg hk]
    simp only [if_neg (show k+2 ≠ 2 by omega),Nat.cast_add,Nat.cast_ofNat,mul_zero,sub_eq_zero] at h
    simpa only [add_zero] using h

theorem center_even (hr : 3 ≤ r) (a : ℕ) :
    center r (2*a) = ((r:ℝ)-1)^(2*a) / (2*a:ℕ) := by
  induction a with
  | zero => simp [center_zero]
  | succ a ih =>
    rw [show 2*(a+1) = 2*a+2 by omega]
    have hp : (0:ℝ) < ↑(2*a+2) := by positivity
    rw [eq_div_iff hp.ne',Nat.cast_add,Nat.cast_ofNat,center_step hr,ih,pow_add]
    by_cases ha : 2*a = 0
    · simp [ha]
    · have hn : (↑(2*a):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
      rw [div_mul_cancel₀ _ hn, if_neg ha, add_zero,mul_comm]

theorem center_odd (hr : 3 ≤ r) (a : ℕ) : center r (2*a+1) = 0 := by
  induction a with
  | zero =>
    have h := congrArg (PowerSeries.coeff 1) (center_differential hr)
    rw [sub_mul,one_mul,mul_assoc,map_sub,PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul',if_neg (by decide : ¬2 ≤ 1),center_weight,
      PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow] at h
    simpa using h
  | succ a ih =>
    have h := center_step hr (2*a+1)
    rw [ih, if_neg (by omega : 2*a+1 ≠ 0),zero_mul,zero_add,mul_zero] at h
    rw [show 2*(a+1)+1 = 2*a+1+2 by omega]
    exact (mul_eq_zero.mp h).resolve_right (by positivity)

theorem cycleTarget_congr {c d : ℕ → ℝ} {j : ℕ} (r : ℕ)
    (h : ∀ i, i ≤ j → c i = d i) : cycleTarget r c j = cycleTarget r d j := by
  unfold cycleTarget logPull
  refine sum_congr rfl fun i hi => ?_
  have ht := mem_range.mp hi
  have he : cycleLog c (center r) (i+1) = cycleLog d (center r) (i+1) := by
    rw [cycleLog,cycleLog,h _ (by omega)]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [h k (by rw [mem_range] at hk; omega)]
  rw [he]

theorem cycleTarget_top {c d : ℕ → ℝ} {k : ℕ} (r : ℕ)
    (h : ∀ i, i ≤ k → c i = d i) :
    cycleTarget r c (k+1) - cycleTarget r d (k+1) =
      (c (k+1)-d (k+1)) / (r:ℝ)^(k+1) := by
  have hs (j : ℕ) (hj : j ≤ k) :
      (∑ i ∈ range ((j+1)/2+1), cycleSign (j+1) i * c i) =
        ∑ i ∈ range ((j+1)/2+1), cycleSign (j+1) i * d i := by
    refine sum_congr rfl fun i hi => ?_
    rw [h i (by rw [mem_range] at hi; omega)]
  simp only [cycleTarget,logPull,Nat.succ_sub_one,sum_range_succ,
    Nat.choose_self,Nat.cast_one]
  rw [add_sub_add_comm, ← sum_sub_distrib]
  have hh (j : ℕ) (hj : j < k) :
      cycleLog c (center r) (j+1) = cycleLog d (center r) (j+1) := by
    rw [cycleLog,cycleLog,h (j+1) hj,hs j hj.le]
  rw [sum_eq_zero (fun j hj => by rw [hh j (mem_range.mp hj), sub_self]),
    zero_add,cycleLog,cycleLog,hs k le_rfl]
  ring

end Virial.RandomMatching

/-! Structure of the limiting virial supremum for integer inventories. -/
open Filter Topology
namespace Virial.RandomMatching

def virialWeight (r k : ℕ) : ℝ := (k:ℝ) * (k-1) / (2 - 1/(r:ℝ)^(k-1))

def virialTerm (r : ℕ) (c : ℕ → ℕ) (k : ℕ) : ℝ :=
  virialWeight r k * |cycleTarget r (fun i => c i) k|

def virialSup (r : ℕ) (c : ℕ → ℕ) : ℝ :=
  sSup {x | ∃ k : ℕ, 2 ≤ k ∧ x = virialTerm r c k}

variable {r k : ℕ} {c : ℕ → ℕ}

theorem virialWeight_pos (hr : 3 ≤ r) (hk : 2 ≤ k) : 0 < virialWeight r k := by
  have h : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have h' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (1:ℝ) ≤ (r:ℝ)^(k-1) := one_le_pow₀ h
  have hh := (div_le_one (zero_lt_one.trans_le hp)).mpr hp
  exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem virialSup_attained (hr : 3 ≤ r) (ht : Tendsto (virialTerm r c) atTop (𝓝 0)) :
    ∃ j, 2 ≤ j ∧ virialSup r c = virialTerm r c j ∧
      ∀ i, 2 ≤ i → virialTerm r c i ≤ virialTerm r c j := by
  have hn (k : ℕ) (hk : 2 ≤ k) : 0 ≤ virialTerm r c k :=
    mul_nonneg (virialWeight_pos hr hk).le (abs_nonneg _)
  have he : ∃ j, 2 ≤ j ∧ ∀ i, 2 ≤ i → virialTerm r c i ≤ virialTerm r c j := by
    by_cases h : ∃ i, 2 ≤ i ∧ 0 < virialTerm r c i
    · obtain ⟨i,hi,hp⟩ := h
      obtain ⟨b,hb⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hp))
      obtain ⟨j,hj,_,_,hg⟩ := orderMax_attained (hi.trans (le_max_left i b)) (virialTerm r c)
      refine ⟨j,hj,fun l hl => ?_⟩
      by_cases h' : l ≤ max i b
      · exact hg l hl h'
      · exact (hb l (by omega)).le.trans (hg i hi (le_max_left _ _))
    · push_neg at h
      exact ⟨2,le_rfl,fun i hi => (h i hi).trans (hn 2 le_rfl)⟩
  obtain ⟨j,hj,h⟩ := he
  have hu : IsGreatest {x | ∃ k : ℕ, 2 ≤ k ∧ x = virialTerm r c k} (virialTerm r c j) := by
    refine ⟨⟨j,hj,rfl⟩,?_⟩
    rintro _ ⟨k,hk,rfl⟩
    exact h k hk
  exact ⟨j,hj,hu.csSup_eq,h⟩

def virialAtoms (r : ℕ) : Set ℝ := ⋃ k : ℕ, Set.range (fun z : Fin (k+1) → ℕ =>
  virialTerm r (fun i => if hi : i ≤ k then z ⟨i,by omega⟩ else 0) k)

theorem virialAtoms_countable (r : ℕ) : (virialAtoms r).Countable :=
  Set.countable_iUnion fun _ => Set.countable_range _

theorem virialSup_mem (hr : 3 ≤ r) (ht : Tendsto (virialTerm r c) atTop (𝓝 0)) :
    virialSup r c ∈ virialAtoms r := by
  obtain ⟨j,_,he,_⟩ := virialSup_attained hr ht
  refine Set.mem_iUnion.mpr ⟨j, fun i => c i.val, ?_⟩
  rw [he]
  simp only [virialTerm]
  refine congrArg (fun x : ℝ => virialWeight r j * |x|) ?_
  apply cycleTarget_congr
  intro i hi
  simp [hi]

/-- For any upper threshold, large enough four-cycle counts force a larger
supremum for every decaying inventory with no cycles of length below four. -/
theorem virialSup_four (hr : 3 ≤ r) (M : ℝ) :
    ∃ b : ℕ, ∀ c : ℕ → ℕ, (∀ i, i < 4 → c i = 0) → b ≤ c 4 →
      Tendsto (virialTerm r c) atTop (𝓝 0) → M < virialSup r c := by
  let d := fun _ : ℕ => (0:ℝ)
  let u := cycleTarget r d 4
  have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hw := virialWeight_pos hr (by decide : 2 ≤ 4)
  obtain ⟨b,hb⟩ := exists_nat_gt ((M / virialWeight r 4 - u) * (r:ℝ)^4)
  refine ⟨b,fun c h₀ h₄ ht => ?_⟩
  obtain ⟨j,_,he,h⟩ := virialSup_attained hr ht
  have ha := cycleTarget_top (c := fun i => (c i:ℝ)) (d := d) (k := 3) r
    (fun i hi => by simp [d,h₀ i (by omega)])
  change cycleTarget r (fun i => (c i:ℝ)) 4 - u = ((c 4:ℝ) - 0) / (r:ℝ)^4 at ha
  rw [sub_zero] at ha
  rw [he]
  refine lt_of_lt_of_le ?_ (h 4 (by decide))
  rw [virialTerm,mul_comm,← div_lt_iff₀ hw]
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  have hl := (lt_div_iff₀ (pow_pos hp 4)).mpr (hb.trans_le (Nat.cast_le.mpr h₄))
  linarith

end Virial.RandomMatching
