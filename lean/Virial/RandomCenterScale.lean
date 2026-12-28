import Virial.RandomLattice

/-!
The center and normalization of the maximum graph error.
For real degree r > 2 and positive integer n, the center is the unique
x > 1 solving (x - 1) r^(x - 1) = 2n. At n = 0 its value is 1.
-/

noncomputable section
open Filter

namespace Virial.RandomMatching

def centerEquation (r x : ℝ) : ℝ := (x - 1) * r ^ (x - 1)

theorem centerEquation_continuous {r : ℝ} (hr : 2 < r) :
    Continuous (centerEquation r) := by
  unfold centerEquation
  simp only [Real.rpow_def_of_pos (by linarith : 0 < r)]
  fun_prop

theorem centerEquation_strictMonoOn {r : ℝ} (hr : 2 < r) :
    StrictMonoOn (centerEquation r) (Set.Ici 1) := by
  intro x _ y hy hxy
  have hy₁ : 1 ≤ y := hy
  have hx : 0 < r ^ (x - 1) := Real.rpow_pos_of_pos (by linarith : 0 < r) _
  have hpow : r ^ (x - 1) ≤ r ^ (y - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ r) (by linarith)
  calc
    centerEquation r x < (y - 1) * r ^ (x - 1) :=
      mul_lt_mul_of_pos_right (sub_lt_sub_right hxy 1) hx
    _ ≤ centerEquation r y := mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hy₁)

/-- Bracket the center by two explicit endpoints before applying the intermediate value theorem. -/
theorem exists_graphCenter_Icc {r : ℝ} (hr : 2 < r) (n : ℕ) :
    ∃ x ∈ Set.Icc (1 : ℝ) (1 + 2 * (n : ℝ)), centerEquation r x = 2 * (n : ℝ) := by
  have hn : 0 ≤ 2 * (n : ℝ) := by positivity
  have h₀ : centerEquation r 1 ≤ 2 * (n : ℝ) := by
    simpa [centerEquation] using hn
  have h₁ : 2 * (n : ℝ) ≤ centerEquation r (1 + 2 * (n : ℝ)) := by
    have he : 1 + 2 * (n : ℝ) - 1 = 2 * (n : ℝ) := by ring
    rw [centerEquation, he]
    exact le_mul_of_one_le_right hn (Real.one_le_rpow (by linarith : 1 ≤ r) hn)
  exact intermediate_value_Icc (by linarith : (1 : ℝ) ≤ 1 + 2 * (n : ℝ))
    (centerEquation_continuous hr).continuousOn
    (show 2 * (n : ℝ) ∈ Set.Icc (centerEquation r 1)
      (centerEquation r (1 + 2 * (n : ℝ))) from ⟨h₀, h₁⟩)

def graphCenter (r : ℝ) (n : ℕ) : ℝ :=
  if hr : 2 < r then Classical.choose (exists_graphCenter_Icc hr n) else 1

theorem graphCenter_spec {r : ℝ} (hr : 2 < r) (n : ℕ) :
    graphCenter r n ∈ Set.Icc (1 : ℝ) (1 + 2 * (n : ℝ)) ∧
      centerEquation r (graphCenter r n) = 2 * (n : ℝ) := by
  rw [graphCenter, dif_pos hr]
  exact Classical.choose_spec (exists_graphCenter_Icc hr n)

theorem graphCenter_eq {r : ℝ} (hr : 2 < r) (n : ℕ) :
    (graphCenter r n - 1) * r ^ (graphCenter r n - 1) = 2 * (n : ℝ) :=
  (graphCenter_spec hr n).2

theorem graphCenter_ge_one {r : ℝ} (hr : 2 < r) (n : ℕ) :
    1 ≤ graphCenter r n := (graphCenter_spec hr n).1.1

theorem graphCenter_zero {r : ℝ} (hr : 2 < r) : graphCenter r 0 = 1 := by
  have hu := (graphCenter_spec hr 0).1.2
  exact le_antisymm (by simpa using hu) (graphCenter_ge_one hr 0)

theorem graphCenter_gt_one {r : ℝ} (hr : 2 < r) {n : ℕ} (hn : 0 < n) :
    1 < graphCenter r n := by
  rcases lt_or_eq_of_le (graphCenter_ge_one hr n) with h | h
  · exact h
  · have he := graphCenter_eq hr n
    rw [← h, sub_self, zero_mul] at he
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    linarith

theorem graphCenter_unique {r x : ℝ} (hr : 2 < r) {n : ℕ} (hx : 1 ≤ x)
    (he : (x - 1) * r ^ (x - 1) = 2 * (n : ℝ)) : x = graphCenter r n := by
  apply (centerEquation_strictMonoOn hr).injOn (show x ∈ Set.Ici (1 : ℝ) from hx)
    (show graphCenter r n ∈ Set.Ici (1 : ℝ) from graphCenter_ge_one hr n)
  exact he.trans (graphCenter_eq hr n).symm

theorem existsUnique_graphCenter {r : ℝ} (hr : 2 < r) {n : ℕ} (hn : 0 < n) :
    ∃! x : ℝ, 1 < x ∧ (x - 1) * r ^ (x - 1) = 2 * (n : ℝ) := by
  refine ⟨graphCenter r n, ⟨graphCenter_gt_one hr hn, graphCenter_eq hr n⟩, ?_⟩
  intro x hx
  exact graphCenter_unique hr hx.1.le hx.2

theorem graphCenter_strictMono {r : ℝ} (hr : 2 < r) : StrictMono (graphCenter r) := by
  intro m n hmn
  have hmn' : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  by_contra! h
  have hle := (centerEquation_strictMonoOn hr).monotoneOn
    (show graphCenter r n ∈ Set.Ici (1 : ℝ) from graphCenter_ge_one hr n)
    (show graphCenter r m ∈ Set.Ici (1 : ℝ) from graphCenter_ge_one hr m) h
  rw [(graphCenter_spec hr n).2, (graphCenter_spec hr m).2] at hle
  linarith

theorem graphCenter_tendsto_atTop {r : ℝ} (hr : 2 < r) :
    Tendsto (graphCenter r) atTop atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt (centerEquation r b)
  refine eventually_atTop.2 ⟨N, ?_⟩
  intro n hn
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 ≤ (n : ℝ) := by positivity
  by_contra! h
  have hx := graphCenter_ge_one hr n
  have hlt := centerEquation_strictMonoOn hr
    (show graphCenter r n ∈ Set.Ici (1 : ℝ) from hx)
    (show b ∈ Set.Ici (1 : ℝ) from hx.trans h.le) h
  rw [(graphCenter_spec hr n).2] at hlt
  linarith

/-- Exact conversion from the reference margin to an offset from the center. -/
theorem graphCenter_shift {r : ℝ} (hr : 2 < r) (n : ℕ) (k : ℝ) :
    2 * (n : ℝ) * r ^ (1 - k) =
      (graphCenter r n - 1) * r ^ (-(k - graphCenter r n)) := by
  rw [← graphCenter_eq hr n, mul_assoc, ← Real.rpow_add (by linarith : 0 < r),
    show graphCenter r n - 1 + (1 - k) = -(k - graphCenter r n) by ring]

/-- The normalizing factor includes the lattice correction at the actual center. -/
def graphScale (r : ℝ) (n : ℕ) : ℝ :=
  2 * graphCenter r n ^ ((1 : ℝ) / 4) * latticeTheta r ^ graphCenter r n *
    latticePeak r (graphCenter r n)

theorem graphScale_pos {r : ℝ} (hr : 2 < r) (n : ℕ) : 0 < graphScale r n := by
  have hx : 0 < graphCenter r n := lt_of_lt_of_le zero_lt_one (graphCenter_ge_one hr n)
  unfold graphScale
  exact mul_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hx _))
    (Real.rpow_pos_of_pos (latticeTheta_pos hr) _)) (latticePeak_pos hr _)

theorem graphScale_bounds {r : ℝ} (hr : 2 < r) (n : ℕ) :
    latticeTheta r * graphCenter r n ^ ((1 : ℝ) / 4) * latticeTheta r ^ graphCenter r n ≤
      graphScale r n ∧
    graphScale r n ≤ 2 * graphCenter r n ^ ((1 : ℝ) / 4) * latticeTheta r ^ graphCenter r n := by
  have hx : 0 < graphCenter r n := lt_of_lt_of_le zero_lt_one (graphCenter_ge_one hr n)
  have ht := latticeTheta_pos hr
  have hp : 0 ≤ 2 * graphCenter r n ^ ((1 : ℝ) / 4) * latticeTheta r ^ graphCenter r n :=
    by positivity
  obtain ⟨hl, hu⟩ := latticePeak_bounds hr (graphCenter r n)
  unfold graphScale
  constructor
  · calc
      _ = 2 * graphCenter r n ^ ((1 : ℝ) / 4) * latticeTheta r ^ graphCenter r n *
          (latticeTheta r / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hp
  · exact mul_le_of_le_one_right hp hu

end Virial.RandomMatching
