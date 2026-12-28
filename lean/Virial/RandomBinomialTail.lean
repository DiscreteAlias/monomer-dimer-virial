import Virial.RandomBinomialRemainder
import Virial.RandomFlowBox
import Virial.RandomFixedCounts

/-!
# Uniform absolute coefficient estimates below the critical radius

Poisson smoothing bounds the first absolute centered moment of each
coordinate by its standard deviation. At the critical radius the
binomial profile then bounds the expected absolute coefficient by r+2,
uniformly in both the inventory length and the order. The resulting
geometric majorant controls the entire weighted tail in probability.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Profile
open Inventory Stein Stein.Smoothing

variable {r m k : ℕ} {S x : ℝ}

private theorem absolute_deviation {u : ℝ} (hu : 0 ≤ u) (s : Finset ℕ) :
    ∑ z ∈ s, |mass u z * (|(z:ℝ)-u|)| ≤ Real.sqrt u := by
  have he (z : ℕ) : |mass u z * (|(z:ℝ)-u|)| = u * |shift u z| := by
    have h := congrArg (fun t : ℝ => |t|) (shift_identity u z)
    simp only [abs_mul,abs_of_nonneg hu,abs_of_nonneg (mass_nonneg hu z)] at h
    rw [abs_mul,abs_abs,h,abs_of_nonneg (mass_nonneg hu z),mul_comm]
  simp only [he,← mul_sum]
  rcases hu.eq_or_lt with hz | hp
  · simp [← hz]
  have hs := shift_l1 hp
  refine (mul_le_mul_of_nonneg_left ((hs.1.sum_le_tsum s
    (fun z _ => abs_nonneg _)).trans hs.2) hu).trans_eq ?_
  rw [← mul_div_assoc,mul_one,div_eq_iff (Real.sqrt_pos.mpr hp).ne',← sq,Real.sq_sqrt hu]

theorem coordinate_deviation_le (hr : 3 ≤ r) (T : Finset (Inventory.Vector m))
    (i : Fin (m+1)) :
    ∑ v ∈ T, poisson r m v * |(v i:ℝ) - parameter r i.val| ≤
      Real.sqrt (parameter r i.val) := by
  let f (l : Fin (m+1)) (z : ℕ) := mass (parameter r l.val) z *
    (if l = i then |(z:ℝ)-parameter r i.val| else 1)
  have he (v : Inventory.Vector m) :
      poisson r m v * |(v i:ℝ) - parameter r i.val| = ∏ l, f l (v l) := by
    unfold f poisson productMass
    rw [prod_mul_distrib]
    have h : (∏ l : Fin (m+1), if l = i then |(v l:ℝ)-parameter r i.val| else 1) =
        |(v i:ℝ)-parameter r i.val| := by
      rw [← mul_prod_erase _ _ (mem_univ i),if_pos rfl,
        prod_eq_one (fun l hl => if_neg (mem_erase.mp hl).1),mul_one]
    rw [h]
  simp only [he]
  refine (le_abs_self _).trans (Flow.box_one T f i ?_ ?_)
  · intro s
    simpa only [f,if_true] using absolute_deviation (parameter_nonneg hr i.val) s
  · intro l hl s
    have h := mass_nonneg (parameter_nonneg hr l.val)
    simp only [f,if_neg hl,mul_one,abs_of_nonneg (h _)]
    exact sum_le_hasSum s (fun z _ => h z) (mass_total _)

theorem length_deviation_le (hr : 3 ≤ r) (T : Finset (Inventory.Vector m))
    {j : ℕ} (hj : j ≤ m) :
    ∑ v ∈ T, poisson r m v * |extend v j - parameter r j| ≤ a r ^ j := by
  let i : Fin (m+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  have ha := a_pos hr
  simp only [extend,dif_pos hj]
  refine (coordinate_deviation_le hr T i).trans ?_
  change Real.sqrt (parameter r j) ≤ a r ^ j
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [← pow_mul,Nat.mul_comm j 2,pow_mul,a_sq hr,parameter]
  have h : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hq : 0 ≤ (r:ℝ)-1 := by linarith
  split
  · rename_i he
    exact div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ j by omega))
  · positivity

theorem poisson_linear_finite (hr : 3 ≤ r) (T : Finset (Inventory.Vector m)) (hk : k ≤ m) :
    ∑ v ∈ T, poisson r m v * |linear r k (extend v)| ≤ (k:ℝ) := by
  have ha := a_pos hr
  calc
    _ ≤ ∑ v ∈ T, poisson r m v * ∑ j ∈ range (k+1),
        |weight r k j * (extend v j - parameter r j)| :=
      sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
        (abs_sum_le_sum_abs _ _) (poisson_nonneg hr v)
    _ = ∑ j ∈ range (k+1), weight r k j *
        ∑ v ∈ T, poisson r m v * |extend v j - parameter r j| := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun v _ => ?_
      rw [abs_mul,abs_of_nonneg (weight_nonneg hr _ _),mul_left_comm]
    _ ≤ ∑ j ∈ range (k+1), (k:ℝ) * binomialMass r k j := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range_succ_iff.mp hj
      refine (mul_le_mul_of_nonneg_left (length_deviation_le hr T (hj'.trans hk))
        (weight_nonneg hr _ _)).trans ?_
      rw [weight,mul_right_comm,div_mul_cancel₀ _ (by positivity)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj') (binomialMass_nonneg _ _ _)
    _ = _ := by rw [← mul_sum,binomialMass_total,mul_one]

theorem critical_mean_finite (hr : 3 ≤ r) (T : Finset (Inventory.Vector m)) (hk : k ≤ m) :
    ∑ v ∈ T, poisson r m v * (criticalRadius r ^ k * |cycleTarget r (extend v) k|) ≤
      (r:ℝ)+2 := by
  by_cases hk₀ : k = 0
  · simp only [hk₀,cycleTarget_zero,abs_zero,mul_zero,sum_const_zero]
    positivity
  have hp : 0 < k := Nat.pos_of_ne_zero hk₀
  have hρ := zero_lt_one.trans (criticalRadius_bounds hr).1
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hp
  calc
    _ ≤ ∑ v ∈ T, (poisson r m v * |linear r k (extend v)| +
        poisson r m v * |remainder r k (extend v)|) / k := by
      refine sum_le_sum fun v _ => ?_
      rw [← abs_of_nonneg (pow_nonneg hρ.le k),← abs_mul,critical_cycleTarget hr hp,
        abs_div,Nat.abs_cast,← mul_div_assoc,← mul_add]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (abs_add_le _ _) (poisson_nonneg hr v)) (by positivity)
    _ ≤ ((k:ℝ) + ((r:ℝ)-1+2)) / k := by
      rw [← sum_div,sum_add_distrib]
      exact div_le_div_of_nonneg_right (add_le_add (poisson_linear_finite hr T hk)
        (poisson_remainder_finite hr T k)) (by positivity)
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [le_mul_of_one_le_right (show 0 ≤ (r:ℝ)+1 by positivity) hk']

theorem critical_mean (hr : 3 ≤ r) (hk : k ≤ m) :
    Summable (fun v => poisson r m v * (criticalRadius r ^ k *
      |cycleTarget r (extend v) k|)) ∧
      ∑' v, poisson r m v * (criticalRadius r ^ k * |cycleTarget r (extend v) k|) ≤
        (r:ℝ)+2 := by
  have hρ := zero_lt_one.trans (criticalRadius_bounds hr).1
  have hs : Summable (fun v => poisson r m v *
      (criticalRadius r ^ k * |cycleTarget r (extend v) k|)) :=
    summable_of_sum_le (fun v => mul_nonneg (poisson_nonneg hr v) (by positivity))
      (fun T => critical_mean_finite hr T hk)
  exact ⟨hs,le_of_tendsto' hs.hasSum fun T => critical_mean_finite hr T hk⟩

/-- Sum over all orders from b to the inventory cutoff, inclusive. -/
def subcriticalTail (r : ℕ) (S : ℝ) (b : ℕ) (v : Inventory.Vector m) : ℝ :=
  ∑ j ∈ range (m+1-b), S^(b+j) * |cycleTarget r (extend v) (b+j)|

theorem tail_mean_finite (hr : 3 ≤ r) (hS : 0 ≤ S) (hu : S < criticalRadius r)
    (T : Finset (Inventory.Vector m)) (b : ℕ) :
    ∑ v ∈ T, poisson r m v * subcriticalTail r S b v ≤
      ((r:ℝ)+2) * (S / criticalRadius r)^b * (1 - S / criticalRadius r)⁻¹ := by
  have hρ := zero_lt_one.trans (criticalRadius_bounds hr).1
  let q := S / criticalRadius r
  have hq : 0 ≤ q := div_nonneg hS hρ.le
  have hq' : q < 1 := (div_lt_one hρ).mpr hu
  simp only [subcriticalTail,mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ range (m+1-b), ((r:ℝ)+2) * q^b * q^j := by
      refine sum_le_sum fun j hj => ?_
      have hj' : b+j ≤ m := by have h := mem_range.mp hj; omega
      have he : S^(b+j) = q^(b+j) * criticalRadius r ^ (b+j) := by
        rw [← mul_pow,show q * criticalRadius r = S from div_mul_cancel₀ _ hρ.ne']
      rw [mul_assoc,← pow_add,mul_comm ((r:ℝ)+2)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (critical_mean_finite hr T hj')
        (pow_nonneg hq (b+j)))
      rw [mul_sum]
      refine sum_le_sum fun v _ => ?_
      rw [he,mul_assoc,mul_left_comm]
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_le_hasSum _ (fun j _ => pow_nonneg hq j) (hasSum_geometric_of_lt_one hq hq'))
        (by positivity)

theorem tail_probability_le (hr : 3 ≤ r) (hS : 0 ≤ S) (hu : S < criticalRadius r)
    (hx : 0 < x) (b m : ℕ) :
    poissonEvent r (fun v : Inventory.Vector m => x ≤ subcriticalTail r S b v) ≤
      ((r:ℝ)+2) * (S / criticalRadius r)^b * (1 - S / criticalRadius r)⁻¹ / x := by
  let f (v : Inventory.Vector m) :=
    @ite ℝ (x ≤ subcriticalTail r S b v) (Classical.propDecidable _) (poisson r m v) 0
  have hs : Summable f := by
    refine Summable.of_nonneg_of_le ?_ ?_ (poisson_total hr m).summable
    · intro v
      unfold f
      split
      · exact poisson_nonneg hr v
      · exact le_rfl
    · intro v
      unfold f
      split
      · exact le_rfl
      · exact poisson_nonneg hr v
  refine le_of_tendsto' hs.hasSum fun T => (le_div_iff₀ hx).mpr ?_
  rw [sum_mul]
  refine le_trans ?_ (tail_mean_finite hr hS hu T b)
  refine sum_le_sum fun v _ => ?_
  unfold f
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_left h (poisson_nonneg hr v)
  · rw [zero_mul]
    exact mul_nonneg (poisson_nonneg hr v) (sum_nonneg fun j _ => by positivity)

theorem tail_probability_small (hr : 3 ≤ r) (hS : 0 ≤ S) (hu : S < criticalRadius r)
    (hx : 0 < x) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ b : ℕ in atTop, ∀ m : ℕ,
      poissonEvent r (fun v : Inventory.Vector m => x ≤ subcriticalTail r S b v) < δ := by
  have hρ := zero_lt_one.trans (criticalRadius_bounds hr).1
  have ht := (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hS hρ.le) ((div_lt_one hρ).mpr hu)).const_mul ((r:ℝ)+2)).mul_const
      (1 - S / criticalRadius r)⁻¹).div_const x
  rw [mul_zero,zero_mul,zero_div] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with b hb
  exact fun m => (tail_probability_le hr hS hu hx b m).trans_lt hb

end Virial.RandomMatching.Profile
