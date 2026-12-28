import Virial.RandomMaximumTail
import Virial.RandomCenterScale
import Virial.RandomMarginLimits

/-!
# A finite window for the graph maximum

The scaled error at each order factors into a normalized coefficient,
a deterministic finite-size correction and the lattice profile divided
by its peak. The bounds below use the actual graph residual. The two
tails involve disjoint ranges of coefficients.
-/

noncomputable section
open Finset
namespace Virial.RandomMatching

variable {n r m k : ℕ} {b a : ℝ}

private theorem graph_real_degree (hr : 3 ≤ r) : 2 < (r : ℝ) := by
  exact_mod_cast (show 2 < r by omega)

def graphAmplitude (n r : ℕ) (h : ℕ → ℝ) (k : ℕ) : ℝ :=
  (k : ℝ)^((3 : ℝ)/4) * |coeff n h k| / latticeTheta r ^ (k : ℝ)

def graphCorrection (n r k : ℕ) : ℝ :=
  (k : ℝ)^((1 : ℝ)/4) / graphCenter r n ^ ((1 : ℝ)/4) *
    ((1 + (r : ℝ)^(-((k : ℝ)-graphCenter r n))) / (2*(k : ℝ)*coeff n (dRef n r) k))

def graphCorrectionBound (n r m : ℕ) : ℝ :=
  (m : ℝ)^((1 : ℝ)/4) / graphCenter r n ^ ((1 : ℝ)/4) *
    (max 1 (((m : ℝ)-1)/(graphCenter r n - 1)) / (1 - (m : ℝ)^2/n))

def graphPhase (n r k : ℕ) : ℝ :=
  latticeProfile r ((k : ℝ)-graphCenter r n) / latticePeak r (graphCenter r n)

def scaledGraphOrder (n r : ℕ) (h : ℕ → ℝ) (k : ℕ) : ℝ :=
  orderError n h (dRef n r) k / graphScale r n

theorem graphPhase_bounds (hr : 3 ≤ r) (n k : ℕ) :
    0 < graphPhase n r k ∧ graphPhase n r k ≤ 1 := by
  have hr' := graph_real_degree hr
  have hp := latticePeak_pos hr' (graphCenter r n)
  have hv := latticeValue_le_peak hr' (graphCenter r n) (k : ℤ)
  unfold latticeValue at hv
  push_cast at hv
  exact ⟨div_pos (latticeProfile_pos hr' _) hp, (div_le_one hp).mpr hv⟩

theorem graphAmplitude_nonneg (hr : 3 ≤ r) (n k : ℕ) (h : ℕ → ℝ) :
    0 ≤ graphAmplitude n r h k := by
  have ht := latticeTheta_pos (graph_real_degree hr)
  unfold graphAmplitude
  positivity

theorem graphCorrection_nonneg (hr : 3 ≤ r) (hk : 2 ≤ k) (hkn : k ≤ n) :
    0 ≤ graphCorrection n r k := by
  have hx := graphCenter_ge_one (graph_real_degree hr) n
  have hx' : 0 < graphCenter r n := by linarith
  have hd := coeff_margin_pos (by omega : 2 ≤ r) hk hkn (Or.inl rfl)
  unfold graphCorrection
  positivity

/-- No asymptotic replacement of the reference difference occurs here. -/
theorem scaledGraphOrder_eq (hr : 3 ≤ r) (hk : 2 ≤ k) (hkn : k ≤ n) (h : ℕ → ℝ) :
    scaledGraphOrder n r h k =
      graphAmplitude n r h k * graphCorrection n r k * graphPhase n r k := by
  have hr' := graph_real_degree hr
  have hx : 0 < graphCenter r n := zero_lt_one.trans_le (graphCenter_ge_one hr' n)
  have ht := latticeTheta_pos hr'
  have hp := latticePeak_pos hr' (graphCenter r n)
  have hd := coeff_margin_pos (by omega : 2 ≤ r) hk hkn (Or.inl rfl)
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hq : (k : ℝ)^((3 : ℝ)/4) = (k : ℝ) / (k : ℝ)^((1 : ℝ)/4) := by
    rw [eq_div_iff (Real.rpow_pos_of_pos hk' _).ne', ← Real.rpow_add hk',
      show (3 : ℝ)/4 + 1/4 = 1 by norm_num, Real.rpow_one]
  unfold scaledGraphOrder orderError graphScale graphAmplitude graphCorrection graphPhase latticeProfile
  rw [hq, Real.rpow_sub ht]
  field_simp

private theorem graph_margin_offset (hr : 3 ≤ r) (hk : 2 ≤ k) (n : ℕ) :
    2 * (k : ℝ) * (1 / (2*(k : ℝ)) + (n : ℝ) / ((r : ℝ)^(k-1)*k*((k : ℝ)-1))) =
      1 + (graphCenter r n - 1) * (r : ℝ)^(-((k : ℝ)-graphCenter r n)) / ((k : ℝ)-1) := by
  have hr' := graph_real_degree hr
  have hr₀ : (0 : ℝ) < r := by linarith
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) < k := by linarith
  have hk₁ : 0 < (k : ℝ)-1 := by linarith
  have he : (r : ℝ)^(1-(k : ℝ)) = 1/(r : ℝ)^(k-1) := by
    rw [show 1-(k : ℝ) = -((k-1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring,
      Real.rpow_neg hr₀.le, Real.rpow_natCast, one_div]
  rw [← graphCenter_shift hr' n (k : ℝ), he]
  field_simp

private theorem window_ratio_bound {x z t u c Q : ℝ} (hz : 0 ≤ z)
    (ht : 0 < t) (hu : 0 < u) (hc : 1 ≤ c) (htc : t ≤ c*x) (hq : 0 < Q)
    (hQ : u*(1 + x*z/t) ≤ Q) : (1+z)/Q ≤ c/u := by
  have he : z ≤ c * (x*z/t) := by
    rw [← mul_div_assoc, le_div_iff₀ ht]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right htc hz).trans_eq (mul_assoc c x z))
    exact (mul_comm z t).le
  have hs : 1+z ≤ c*(1 + x*z/t) := by
    rw [mul_add, mul_one]
    exact add_le_add hc he
  rw [div_le_div_iff₀ hq hu]
  calc
    _ ≤ c*(1 + x*z/t)*u := mul_le_mul_of_nonneg_right hs hu.le
    _ = c*(u*(1 + x*z/t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hQ (zero_le_one.trans hc)

/-- Uniform in k through m. The bound stays bounded when m/x is bounded,
x tends to infinity and m²/n tends to zero. -/
theorem graphCorrection_bound (hr : 3 ≤ r) (hk : 2 ≤ k) (hkm : k ≤ m) (hm : m^2 < n) :
    graphCorrection n r k ≤ graphCorrectionBound n r m := by
  have hr' := graph_real_degree hr
  have hn : 0 < n := by omega
  have hkn : k^2 < n := (Nat.pow_le_pow_left hkm 2).trans_lt hm
  have hkn' : k ≤ n := by
    have hv : k ≤ k^2 := by rw [sq]; exact Nat.le_mul_of_pos_right k (by omega)
    omega
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₁ : 0 < (k : ℝ)-1 := by linarith
  have hu : 0 < 1 - (m : ℝ)^2/n := by
    rw [sub_pos, div_lt_one (Nat.cast_pos.mpr hn)]
    exact_mod_cast hm
  have hx := sub_pos.mpr (graphCenter_gt_one hr' hn)
  have hx₀ : 0 < graphCenter r n := by linarith
  have hd := coeff_margin_pos (by omega : 2 ≤ r) hk hkn' (Or.inl rfl)
  have hq : 0 < 2*(k : ℝ) * coeff n (dRef n r) k := by
    have hk₀ : (0 : ℝ) < k := by linarith
    positivity
  have hQ : (1 - (m : ℝ)^2/n) *
      (1 + (graphCenter r n - 1) * (r : ℝ)^(-((k : ℝ)-graphCenter r n)) / ((k : ℝ)-1)) ≤
      2 * (k : ℝ) * coeff n (dRef n r) k := by
    rw [← graph_margin_offset hr hk n]
    have hu' : 1 - (m : ℝ)^2/n ≤ 1 - (k : ℝ)^2/n :=
      sub_le_sub_left (div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.pow_le_pow_left hkm 2) (Nat.cast_nonneg n)) _
    refine (mul_le_mul_of_nonneg_right hu' (by positivity)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (scaled_graph_sandwich (by omega : 2 ≤ r) hk hkn).1 (by positivity)
  have htc : (k : ℝ)-1 ≤ max 1 (((m : ℝ)-1)/(graphCenter r n-1)) * (graphCenter r n-1) := by
    refine (sub_le_sub_right (Nat.cast_le.mpr hkm : (k : ℝ) ≤ m) 1).trans ?_
    exact (div_le_iff₀ hx).mp (le_max_right _ _)
  unfold graphCorrection graphCorrectionBound
  refine mul_le_mul ?_ (window_ratio_bound (by positivity) hk₁ hu
    (le_max_left _ _) htc hq hQ) (by positivity) (by positivity)
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg k)
    (Nat.cast_le.mpr hkm) (by norm_num)) (by positivity)

def graphGeometric (r t : ℝ) : ℝ := min (latticeTheta r ^ t) ((r * latticeTheta r) ^ t)

theorem graphGeometric_bounds {r : ℝ} (hr : 2 < r) (t : ℝ) :
    0 < graphGeometric r t ∧ latticeProfile r t ≤ graphGeometric r t :=
  ⟨(latticeProfile_pos hr t).trans_le
    (le_min (latticeProfile_le_right hr t) (latticeProfile_le_left hr t)),
    le_min (latticeProfile_le_right hr t) (latticeProfile_le_left hr t)⟩

theorem graphGeometric_tail {r t : ℝ} (hr : 2 < r) (hb : b ≤ |t|) :
    graphGeometric r t ≤ max (latticeTheta r ^ b) ((r * latticeTheta r) ^ (-b)) := by
  unfold graphGeometric
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hb
    exact (min_le_left _ _).trans
      ((Real.rpow_le_rpow_of_exponent_ge (latticeTheta_pos hr)
        (latticeTheta_lt_one hr).le hb).trans (le_max_left _ _))
  · rw [abs_of_nonpos ht] at hb
    have hr₀ : 0 < r := by linarith
    have hbase : 1 ≤ r * latticeTheta r := by
      rw [latticeTheta, mul_div_cancel₀ _ hr₀.ne']
      exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    exact (min_le_right _ _).trans
      ((Real.rpow_le_rpow_of_exponent_le hbase (show t ≤ -b by linarith)).trans
        (le_max_right _ _))

def graphWindow (n r m : ℕ) (b : ℝ) : Finset ℕ :=
  (Icc 2 m).filter (fun k => |(k : ℝ)-graphCenter r n| ≤ b)

def graphLocalLoss (n r : ℕ) (h : ℕ → ℝ) (a : ℝ) (k : ℕ) : ℝ :=
  |graphAmplitude n r h k - a| + graphAmplitude n r h k * |graphCorrection n r k - 1|

def graphWindowMax (S : Finset ℕ) (A : ℕ → ℝ) : ℝ :=
  sSup {x | ∃ k ∈ S, x = A k}

theorem graphWindowMax_attained {S : Finset ℕ} (hs : S.Nonempty) (A : ℕ → ℝ) :
    ∃ k ∈ S, graphWindowMax S A = A k ∧ ∀ j ∈ S, A j ≤ A k := by
  obtain ⟨k,hk,h⟩ := exists_max_image S A hs
  have ht : IsGreatest {x | ∃ j ∈ S, x = A j} (A k) := by
    refine ⟨⟨k,hk,rfl⟩, ?_⟩
    rintro _ ⟨j,hj,rfl⟩
    exact h j hj
  exact ⟨k,hk,ht.csSup_eq,h⟩

private theorem graphWindowMax_ge {S : Finset ℕ} (hk : k ∈ S) (A : ℕ → ℝ) :
    A k ≤ graphWindowMax S A := by
  obtain ⟨j,_,he,hu⟩ := graphWindowMax_attained ⟨k,hk⟩ A
  rw [he]
  exact hu k hk

/-- The local comparison uses only the finite maximum over the center window. -/
def graphWindowLoss (n r m : ℕ) (b : ℝ) (h : ℕ → ℝ) (a : ℝ) : ℝ :=
  graphWindowMax (graphWindow n r m b) (graphLocalLoss n r h a)

/-- For k ≤ m outside the window, retain the individual geometric weight.
For k > m use the all-order margin including k = n. -/
def graphWindowTail (n r m : ℕ) (b : ℝ) (h : ℕ → ℝ) : ℝ :=
  max (∑ k ∈ Icc 2 m \ graphWindow n r m b,
      graphAmplitude n r h k * graphCorrectionBound n r m *
        (graphGeometric r ((k : ℝ)-graphCenter r n) / latticePeak r (graphCenter r n)))
    (∑ k ∈ Icc (m+1) n, 2 * k * |coeff n h k| / graphScale r n)

theorem graphWindow_peak (hr : 3 ≤ r) (hb : |latticeOffset r| + 1 ≤ b)
    (hl : 2+b ≤ graphCenter r n) (hu : graphCenter r n+b ≤ m) :
    ∃ k ∈ graphWindow n r m b, graphPhase n r k = 1 := by
  have hr' := graph_real_degree hr
  let z := latticeOrder r (graphCenter r n)
  have hz : latticeValue r (graphCenter r n) z = latticePeak r (graphCenter r n) := rfl
  obtain ⟨hd,he⟩ := latticeValue_maximizer_bounds hr' hz
  have h1 := le_abs_self (latticeOffset r)
  have h2 := neg_le_abs (latticeOffset r)
  have hz₁ : 2 ≤ (z : ℝ) := by linarith
  have hz₂ : (z : ℝ) ≤ m := by linarith
  have hi : 2 ≤ z := by exact_mod_cast hz₁
  have hj : z ≤ (m : ℤ) := by exact_mod_cast hz₂
  have hcast : (z.toNat : ℝ) = z := by
    have h := congrArg (fun i : ℤ => (i : ℝ)) (show (z.toNat : ℤ) = z by omega)
    simpa only [Int.cast_natCast] using h
  refine ⟨z.toNat, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
  · rw [hcast, abs_le]
    constructor <;> linarith
  · rw [graphPhase, hcast]
    exact div_self (latticePeak_pos hr' _).ne'

private theorem graph_local_bound {x y w a : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    |x*y*w - a*w| ≤ |x-a| + x*|y-1| := by
  rw [← sub_mul, abs_mul, abs_of_nonneg hw]
  refine (mul_le_of_le_one_right (abs_nonneg _) hw').trans ?_
  rw [show x*y-a = x-a + x*(y-1) by ring]
  refine (abs_add_le _ _).trans_eq ?_
  rw [abs_mul, abs_of_nonneg hx]

theorem graphWindow_local (hr : 3 ≤ r) (hm : m ≤ n) (h : ℕ → ℝ) (a : ℝ)
    (hk : k ∈ graphWindow n r m b) :
    |scaledGraphOrder n r h k - a * graphPhase n r k| ≤ graphWindowLoss n r m b h a := by
  obtain ⟨hk₀,hkm⟩ := mem_Icc.mp (mem_filter.mp hk).1
  rw [scaledGraphOrder_eq hr hk₀ (hkm.trans hm)]
  obtain ⟨hl,hu⟩ := graphPhase_bounds hr n k
  exact (graph_local_bound (graphAmplitude_nonneg hr n k h) hl.le hu).trans
    (graphWindowMax_ge hk (graphLocalLoss n r h a))

theorem graphWindow_outside (hr : 3 ≤ r) (hm : m^2 < n) (h : ℕ → ℝ)
    (hk : 2 ≤ k) (hkn : k ≤ n) (hout : k ∉ graphWindow n r m b) :
    scaledGraphOrder n r h k ≤ graphWindowTail n r m b h := by
  have hr' := graph_real_degree hr
  have hp := latticePeak_pos hr' (graphCenter r n)
  have hs := graphScale_pos hr' n
  unfold graphWindowTail
  by_cases hkm : k ≤ m
  · have hcb := graphCorrection_bound hr hk hkm hm
    have hc := graphCorrection_nonneg hr hk hkn
    have hc' := hc.trans hcb
    refine le_trans ?_ (le_max_left _ _)
    have hmem : k ∈ Icc 2 m \ graphWindow n r m b :=
      mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hk,hkm⟩,hout⟩
    refine le_trans ?_ (single_le_sum (f := fun j =>
      graphAmplitude n r h j * graphCorrectionBound n r m *
        (graphGeometric r ((j : ℝ)-graphCenter r n) / latticePeak r (graphCenter r n)))
      (fun j _ => mul_nonneg (mul_nonneg (graphAmplitude_nonneg hr n j h) hc')
        (div_nonneg (graphGeometric_bounds hr' _).1.le hp.le)) hmem)
    rw [scaledGraphOrder_eq hr hk hkn]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hcb (graphAmplitude_nonneg hr n k h))
      (div_le_div_of_nonneg_right (graphGeometric_bounds hr' _).2 hp.le)
      (graphPhase_bounds hr n k).1.le (mul_nonneg (graphAmplitude_nonneg hr n k h) hc')
  · refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (single_le_sum (f := fun j => 2*j*|coeff n h j| / graphScale r n)
      (fun _ _ => by positivity) (mem_Icc.mpr ⟨(by omega : m+1 ≤ k),hkn⟩))
    exact div_le_div_of_nonneg_right (graph_order_bound (by omega : 2 ≤ r) hk hkn h) hs.le

/-- Deterministic comparison on a nonempty window containing a lattice peak. -/
theorem graphWindow_amplitude (hr : 3 ≤ r) (hm : m ≤ n) (h : ℕ → ℝ) (ha : 0 ≤ a)
    (hp : ∃ k ∈ graphWindow n r m b, graphPhase n r k = 1) :
    |graphWindowMax (graphWindow n r m b) (scaledGraphOrder n r h) - a| ≤
      graphWindowLoss n r m b h a := by
  obtain ⟨j,hj,hp⟩ := hp
  obtain ⟨k,hk,he,hu⟩ := graphWindowMax_attained ⟨j,hj⟩ (scaledGraphOrder n r h)
  have hl := graphWindow_local hr hm h a hj
  rw [hp, mul_one, abs_le] at hl
  have hh := (abs_le.mp (graphWindow_local hr hm h a hk)).2
  have hw := mul_le_of_le_one_right ha (graphPhase_bounds hr n k).2
  rw [he, abs_le]
  constructor
  · linarith only [hl.1, hu j hj]
  · linarith only [hh, hw]

private theorem scaledGraph_attained {g : ℕ → ℝ} (hr : 3 ≤ r) (hn : 2 ≤ n)
    (hg : ∀ j, j ≤ n → 0 < g j) :
    ∃ k, 2 ≤ k ∧ k ≤ n ∧
      maxError n (graphSeq n r g) (dRef n r) / graphScale r n =
        scaledGraphOrder n r (residual n r g) k ∧
      ∀ j, 2 ≤ j → j ≤ n → scaledGraphOrder n r (residual n r g) j ≤
        maxError n (graphSeq n r g) (dRef n r) / graphScale r n := by
  obtain ⟨k,hk,hkn,he,hu⟩ := orderMax_attained hn (orderError n (residual n r g) (dRef n r))
  rw [(matching_maxima hn (by omega : 2 ≤ r) hg).1, he]
  exact ⟨k,hk,hkn,rfl,fun j hj hjn =>
    div_le_div_of_nonneg_right (hu j hj hjn) (graphScale_pos (graph_real_degree hr) n).le⟩

private theorem scaledGraph_at_zero {g : ℕ → ℝ} (hr : 3 ≤ r)
    (hg : ∀ j, j ≤ n → 0 < g j) (hk : 2 ≤ k) (hkn : k ≤ n) :
    scaledGraphOrder n r (residual n r g) k =
      relativeAt (graphSeq n r g) (dRef n r) 0 k / graphScale r n := by
  have he : relativeAt (graphSeq n r g) (dRef n r) 0 k =
      orderError n (residual n r g) (dRef n r) k := by
    apply relativeAt_orderError hkn (margin_pos (by omega : 2 ≤ r) hk
      (by omega : 0+k ≤ n) (Or.inl rfl))
    rw [diff_graphSeq (by omega : 0 < r) hg hk (by omega), add_sub_cancel_left]
  rw [scaledGraphOrder, he]

/-- Compare the full graph maximum with one amplitude. When the two
tails lie below the lower comparison, every maximizing order at zero
lies inside the window and its deterministic phase is nearly maximal. -/
theorem graph_window_comparison {g : ℕ → ℝ} (hr : 3 ≤ r) (hm : m^2 < n)
    (hb : |latticeOffset r| + 1 ≤ b) (hl : 2+b ≤ graphCenter r n)
    (hu : graphCenter r n+b ≤ m) (hg : ∀ j, j ≤ n → 0 < g j) (ha : 0 ≤ a) :
    let h := residual n r g
    let S := graphWindow n r m b
    let W := graphWindowMax S (scaledGraphOrder n r h)
    let E := maxError n (graphSeq n r g) (dRef n r) / graphScale r n
    let L := graphWindowLoss n r m b h a
    let T := graphWindowTail n r m b h
    |W-a| ≤ L ∧ |E-a| ≤ max L T ∧
      (T < a-L → E = W ∧ ∀ k, 2 ≤ k → k ≤ n →
        relativeAt (graphSeq n r g) (dRef n r) 0 k =
          maxError n (graphSeq n r g) (dRef n r) →
        k ∈ S ∧ (1-graphPhase n r k)*a ≤ 2*L) := by
  let h := residual n r g
  let S := graphWindow n r m b
  let W := graphWindowMax S (scaledGraphOrder n r h)
  let E := maxError n (graphSeq n r g) (dRef n r) / graphScale r n
  let L := graphWindowLoss n r m b h a
  let T := graphWindowTail n r m b h
  change |W-a| ≤ L ∧ |E-a| ≤ max L T ∧
      (T < a-L → E = W ∧ ∀ k, 2 ≤ k → k ≤ n →
        relativeAt (graphSeq n r g) (dRef n r) 0 k =
          maxError n (graphSeq n r g) (dRef n r) →
        k ∈ S ∧ (1-graphPhase n r k)*a ≤ 2*L)
  have hp := graphWindow_peak hr hb hl hu
  obtain ⟨j,hj,_⟩ := hp
  obtain ⟨hj₀,hjm⟩ := mem_Icc.mp (mem_filter.mp hj).1
  have hm' : m ≤ n := by
    have hm₂ : m ≤ m^2 := by rw [sq]; exact Nat.le_mul_of_pos_right m (by omega)
    omega
  have hn : 2 ≤ n := by omega
  have hw : |W-a| ≤ L := graphWindow_amplitude hr hm' h ha (graphWindow_peak hr hb hl hu)
  obtain ⟨i,hi,hW,hwi⟩ := graphWindowMax_attained (show S.Nonempty from ⟨j,hj⟩)
    (scaledGraphOrder n r h)
  obtain ⟨k,hk,hkn,hE,hglobal⟩ := scaledGraph_attained hr hn hg
  have hwe : W ≤ E := by
    obtain ⟨hi₀,him⟩ := mem_Icc.mp (mem_filter.mp hi).1
    exact hW.le.trans (hglobal i hi₀ (him.trans hm'))
  have hlow : a-L ≤ E := by linarith only [(abs_le.mp hw).1, hwe]
  have hupper : E ≤ a + max L T := by
    by_cases hkm : k ∈ S
    · have he : E ≤ W := hE.le.trans ((hwi k hkm).trans hW.ge)
      linarith only [he, (abs_le.mp hw).2, le_max_left L T]
    · have he : E ≤ T := hE.le.trans (graphWindow_outside hr hm h hk hkn hkm)
      exact (he.trans (le_max_right L T)).trans (le_add_of_nonneg_left ha)
  refine ⟨hw, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · linarith only [hlow, le_max_left L T]
  · linarith only [hupper]
  intro ht
  have hte := ht.trans_le hlow
  have inside (l : ℕ) (hl₀ : 2 ≤ l) (hln : l ≤ n) (he : E = scaledGraphOrder n r h l) :
      l ∈ S := by
    by_contra hout
    exact hte.not_ge (he.le.trans (graphWindow_outside hr hm h hl₀ hln hout))
  have hkin := inside k hk hkn hE
  refine ⟨le_antisymm (hE.le.trans ((hwi k hkin).trans hW.ge)) hwe, ?_⟩
  intro l hl₀ hln he
  have horder : E = scaledGraphOrder n r h l := by
    rw [scaledGraph_at_zero hr hg hl₀ hln, he]
  have hlin := inside l hl₀ hln horder
  have hlocal : |scaledGraphOrder n r h l - a * graphPhase n r l| ≤ L :=
    graphWindow_local hr hm' h a hlin
  rw [← horder] at hlocal
  exact ⟨hlin, by linarith only [hlow, (abs_le.mp hlocal).2]⟩

end Virial.RandomMatching
