import Virial.RandomBinomialProfile

/-!
# Absolute first moment of the logarithmic remainder

A size-bias identity bounds the first moments in every finite truncation
of the product Poisson law. The factor d/j in each logarithmic power
cancels the two length factors from the mean and the profile. Summing the
remaining geometric series costs at most two units of binomial mass.
Excluding the length-two coordinate costs at most r−1 units.
-/

noncomputable section
open Finset Filter
open scoped Classical
namespace Virial.RandomMatching.Profile
open Inventory Stein Stein.Smoothing

variable {r m k : ℕ}

private theorem birth_factor (r : ℕ) (i : Fin (m+1)) (v : Inventory.Vector m)
    (hv : 0 < v i) :
    poisson r m v * (v i : ℝ) = parameter r i.val * poisson r m (death v i) := by
  let f (l : Fin (m+1)) := mass (parameter r l.val) (v l)
  let g (l : Fin (m+1)) := mass (parameter r l.val) (death v i l)
  have he : (∏ l ∈ univ.erase i, g l) = ∏ l ∈ univ.erase i, f l := by
    refine prod_congr rfl fun l hl => ?_
    simp only [f,g,death,putAt,if_neg (mem_erase.mp hl).1]
  have hi : (v i:ℝ) * f i = parameter r i.val * g i := by
    simp only [f,g,death,putAt,if_pos rfl]
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
    rw [hj,Nat.cast_succ,Nat.succ_sub_one,mass_step]
  change (∏ l, f l) * (v i : ℝ) = parameter r i.val * ∏ l, g l
  rw [← mul_prod_erase univ f (mem_univ i),← mul_prod_erase univ g (mem_univ i),
    he, mul_comm _ (v i:ℝ), ← mul_assoc, hi,mul_assoc]

/-- A coordinate first moment over an arbitrary finite set of inventories. -/
theorem poisson_coordinate_le (hr : 3 ≤ r) (S : Finset (Inventory.Vector m))
    (i : Fin (m+1)) :
    ∑ v ∈ S, poisson r m v * (v i:ℝ) ≤ parameter r i.val := by
  let T := S.filter (fun v => 0 < v i)
  let f : Inventory.Vector m → Inventory.Vector m := fun v => death v i
  have hinj : Set.InjOn f (T : Set (Inventory.Vector m)) := by
    intro v hv w hw h
    have hv' := (mem_filter.mp (show v ∈ T from hv)).2
    have hw' := (mem_filter.mp (show w ∈ T from hw)).2
    funext l
    have he := congrFun h l
    by_cases hl : l = i
    · subst l
      simp only [f,death,putAt,if_pos rfl] at he
      omega
    · simpa only [f,death,putAt,if_neg hl] using he
  calc
    _ = ∑ v ∈ T, poisson r m v * (v i:ℝ) := by
      refine (sum_subset (filter_subset _ _) fun v hv hn => ?_).symm
      have hz : v i = 0 := by
        by_contra h
        exact hn (mem_filter.mpr ⟨hv,Nat.pos_of_ne_zero h⟩)
      rw [hz,Nat.cast_zero,mul_zero]
    _ = parameter r i.val * ∑ w ∈ T.image f, poisson r m w := by
      rw [sum_image hinj,mul_sum]
      exact sum_congr rfl fun v hv => birth_factor r i v (mem_filter.mp hv).2
    _ ≤ _ := mul_le_of_le_one_right (parameter_nonneg hr _) <|
      sum_le_hasSum _ (fun v _ => poisson_nonneg hr v) (poisson_total hr m)

theorem poisson_length_le (hr : 3 ≤ r) (S : Finset (Inventory.Vector m)) (d : ℕ) :
    ∑ v ∈ S, poisson r m v * ((d:ℝ) * |extend v d|) ≤ ((r:ℝ)-1)^d := by
  have hp : (0:ℝ) ≤ (r:ℝ)-1 := by
    have h : (3:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  by_cases hd : d ≤ m
  · let i : Fin (m+1) := ⟨d,Nat.lt_succ_of_le hd⟩
    calc
      _ = (d:ℝ) * ∑ v ∈ S, poisson r m v * (v i:ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun v _ => ?_
        rw [extend,dif_pos hd,Nat.abs_cast,mul_left_comm]
        rfl
      _ ≤ (d:ℝ) * parameter r d :=
        mul_le_mul_of_nonneg_left (poisson_coordinate_le hr S i) (by positivity)
      _ ≤ _ := by
        rw [parameter]
        split
        · rename_i he
          rw [mul_div_cancel₀ _ (by exact_mod_cast (show d ≠ 0 by omega))]
        · rw [mul_zero]
          positivity
  · simp only [extend,dif_neg hd,abs_zero,mul_zero,sum_const_zero]
    positivity

theorem power_factor (j d : ℕ) : (j:ℝ) * |cycleSign j d| ≤ d := by
  by_cases hj : j = 0
  · simp [hj]
  rw [cycleSign]
  split
  · rw [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      Nat.abs_cast,Nat.abs_cast,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hj)]
  · simp

theorem centering_le (hr : 3 ≤ r) (j : ℕ) :
    (j:ℝ) * |parameter r j - center r j| ≤ ((r:ℝ)-1) * a r ^ j := by
  have hp : (0:ℝ) ≤ (r:ℝ)-1 := by
    have h : (3:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have ha := a_pos hr
  by_cases he : Even j
  · obtain ⟨i,hi⟩ := he
    have hj : j = 2*i := by omega
    by_cases h : 4 ≤ j
    · rw [parameter,if_pos ⟨h,⟨i,hi⟩⟩,hj,center_even hr,sub_self,abs_zero,mul_zero]
      positivity
    · rcases (show j = 0 ∨ j = 2 by omega) with h₀ | h₂
      · rw [h₀,Nat.cast_zero,zero_mul]
        positivity
      · have hc : center r 2 = ((r:ℝ)-1)^2 / 2 := by simpa using center_even hr 1
        rw [h₂,parameter,if_neg (by norm_num),hc,zero_sub,abs_neg,
          abs_of_nonneg (by positivity),a_sq hr]
        norm_num
        <;> nlinarith
  · have hj : j = 2*(j/2)+1 := by
      by_contra h
      exact he ⟨j/2,by omega⟩
    have hc : center r j = 0 := hj.symm ▸ center_odd hr (j/2)
    rw [parameter,if_neg (fun h => he h.2),hc,sub_self,abs_zero,mul_zero]
    positivity

theorem correction_le (hr : 3 ≤ r) (z : ℕ → ℝ) (j : ℕ) :
    (j:ℝ) * |correction r z j| ≤ ((r:ℝ)-1) * a r ^ j +
      ∑ d ∈ range (j/2+1), (d:ℝ) * |z d| := by
  rw [correction]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Nat.cast_nonneg j)).trans ?_
  rw [mul_add]
  refine add_le_add (centering_le hr j) ?_
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg j)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (power_factor j d) (abs_nonneg _)

private theorem half_geometric (hr : 3 ≤ r) (j : ℕ) :
    ∑ d ∈ range (j/2+1), ((r:ℝ)-1)^d ≤ 2 * a r ^ j := by
  have h : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hp : (2:ℝ) ≤ (r:ℝ)-1 := by linarith
  have hg (u : ℕ) : ∑ d ∈ range (u+1), ((r:ℝ)-1)^d ≤ 2 * ((r:ℝ)-1)^u := by
    induction u with
    | zero => norm_num
    | succ u ih =>
      rw [sum_range_succ,pow_succ]
      nlinarith [show 0 ≤ ((r:ℝ)-1)^u from pow_nonneg (by linarith) _]
  refine (hg (j/2)).trans ?_
  rw [← a_sq hr, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (a_gt_one hr).le (by omega)) (by norm_num)

theorem poisson_correction_le (hr : 3 ≤ r) (S : Finset (Inventory.Vector m)) (j : ℕ) :
    (∑ v ∈ S, poisson r m v * ((j:ℝ) * |correction r (extend v) j|)) ≤
      ((r:ℝ)-1+2) * a r ^ j := by
  have ha := a_pos hr
  have hp : (0:ℝ) ≤ (r:ℝ)-1 := by
    have h : (3:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  refine (sum_le_sum fun v (_ : v ∈ S) =>
    mul_le_mul_of_nonneg_left (correction_le hr (extend v) j) (poisson_nonneg hr v)).trans ?_
  simp only [mul_add,mul_sum,sum_add_distrib]
  rw [← sum_mul, sum_comm,add_mul]
  refine add_le_add (mul_le_of_le_one_left (by positivity) ?_) ?_
  · exact sum_le_hasSum _ (fun v _ => poisson_nonneg hr v) (poisson_total hr m)
  · exact (sum_le_sum fun d _ => poisson_length_le hr S d).trans (half_geometric hr j)

theorem poisson_remainder_finite (hr : 3 ≤ r) (S : Finset (Inventory.Vector m)) (k : ℕ) :
    ∑ v ∈ S, poisson r m v * |remainder r k (extend v)| ≤ (r:ℝ)-1+2 := by
  have ha := a_pos hr
  calc
    _ ≤ ∑ v ∈ S, poisson r m v * ∑ j ∈ range (k+1),
        |weight r k j * correction r (extend v) j| :=
      sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
        (abs_sum_le_sum_abs _ _) (poisson_nonneg hr v)
    _ = ∑ j ∈ range (k+1), binomialMass r k j / a r ^ j *
        ∑ v ∈ S, poisson r m v * ((j:ℝ) * |correction r (extend v) j|) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun v _ => ?_
      rw [abs_mul,abs_of_nonneg (weight_nonneg hr _ _),weight]
      ring
    _ ≤ ∑ j ∈ range (k+1), binomialMass r k j * ((r:ℝ)-1+2) := by
      refine sum_le_sum fun j _ => ?_
      have h := div_nonneg (binomialMass_nonneg r k j) (pow_nonneg ha.le j)
      refine (mul_le_mul_of_nonneg_left (poisson_correction_le hr S j) h).trans_eq ?_
      field_simp
    _ = _ := by rw [← sum_mul,binomialMass_total,one_mul]

theorem poisson_remainder_le (hr : 3 ≤ r) (m k : ℕ) :
    Summable (fun v => poisson r m v * |remainder r k (extend v)|) ∧
      ∑' v, poisson r m v * |remainder r k (extend v)| ≤ (r:ℝ)-1+2 := by
  have hs : Summable (fun v => poisson r m v * |remainder r k (extend v)|) :=
    summable_of_sum_le (fun v => mul_nonneg (poisson_nonneg hr v) (abs_nonneg _))
      (fun S => poisson_remainder_finite hr S k)
  exact ⟨hs, le_of_tendsto hs.hasSum
    (Eventually.of_forall fun S => poisson_remainder_finite hr S k)⟩

theorem scaled_remainder_le (hr : 3 ≤ r) (m k : ℕ) :
    ∑' v, poisson r m v * |remainder r k (extend v) / (k:ℝ)^(1/4:ℝ)| ≤
      ((r:ℝ)-1+2) / (k:ℝ)^(1/4:ℝ) := by
  have hp : 0 ≤ (k:ℝ)^(1/4:ℝ) := by positivity
  simp only [abs_div,abs_of_nonneg hp]
  simpa only [div_eq_mul_inv,← mul_assoc,tsum_mul_right] using
    div_le_div_of_nonneg_right (poisson_remainder_le hr m k).2 hp

end Virial.RandomMatching.Profile
