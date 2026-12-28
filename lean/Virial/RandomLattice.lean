import Virial.RandomCore

/-!
The deterministic profile for the largest graph error.
The first maximizing order is the ceiling of the shifted center.
There is exactly one other maximizing order when this center is integral.
-/

noncomputable section

namespace Virial.RandomMatching

def latticeTheta (r : ℝ) : ℝ := (1 + Real.sqrt (r - 1)) / r

def latticeProfile (r h : ℝ) : ℝ := latticeTheta r ^ h / (1 + r ^ (-h))

def latticeOffset (r : ℝ) : ℝ := -Real.log (Real.sqrt (r - 1) - 1) / Real.log r

def latticeOrder (r x : ℝ) : ℤ := ⌈x + latticeOffset r⌉

def latticeValue (r x : ℝ) (k : ℤ) : ℝ := latticeProfile r ((k : ℝ) - x)

def latticePeak (r x : ℝ) : ℝ := latticeValue r x (latticeOrder r x)

private lemma lattice_sqrt_gt_one {r : ℝ} (hr : 2 < r) :
    1 < Real.sqrt (r - 1) := by
  have hs := Real.sq_sqrt (by linarith : 0 ≤ r - 1)
  have hp := Real.sqrt_nonneg (r - 1)
  by_contra! h
  nlinarith [mul_nonneg hp (sub_nonneg.mpr h)]

theorem latticeTheta_pos {r : ℝ} (hr : 2 < r) : 0 < latticeTheta r := by
  unfold latticeTheta
  exact div_pos (by positivity) (by linarith)

theorem latticeTheta_lt_one {r : ℝ} (hr : 2 < r) : latticeTheta r < 1 := by
  rw [latticeTheta, div_lt_one (by linarith : 0 < r)]
  have hs := Real.sq_sqrt (by linarith : 0 ≤ r - 1)
  have h := lattice_sqrt_gt_one hr
  nlinarith [mul_pos (by linarith : 0 < Real.sqrt (r - 1)) (sub_pos.mpr h)]

theorem latticeOffset_spec {r : ℝ} (hr : 2 < r) :
    r ^ (-latticeOffset r) = Real.sqrt (r - 1) - 1 := by
  have hlog := Real.log_pos (by linarith : 1 < r)
  have he : Real.log r * (-latticeOffset r) = Real.log (Real.sqrt (r - 1) - 1) := by
    unfold latticeOffset
    field_simp [hlog.ne'] <;> ring
  rw [Real.rpow_def_of_pos (by linarith : 0 < r), he,
      Real.exp_log (sub_pos.mpr (lattice_sqrt_gt_one hr))]

/- The only algebraic relation used in comparing two consecutive weights is
   a² = r - 1, where a is the positive square root. -/
private lemma lattice_step_algebra {r z a : ℝ} (hr : 0 < r) (hz : 0 < z)
    (ha : a ^ 2 = r - 1) (u : ℝ) :
    u * ((1 + a) / r) / (1 + z / r) - u / (1 + z) =
      u * a / ((r + z) * (1 + z)) * (z - (a - 1)) := by
  have hd : 1 + z / r = (r + z) / r := by field_simp <;> ring
  rw [hd]
  have h₁ : 0 < r + z := by positivity
  have h₂ : 0 < 1 + z := by positivity
  field_simp
  rw [show r = a ^ 2 + 1 by linarith]
  ring

private lemma lattice_step_factor {r : ℝ} (hr : 2 < r) (h : ℝ) :
    ∃ c : ℝ, 0 < c ∧ latticeProfile r (h + 1) - latticeProfile r h =
      c * (r ^ (-h) - r ^ (-latticeOffset r)) := by
  have hr₀ : 0 < r := by linarith
  have hz := Real.rpow_pos_of_pos hr₀ (-h)
  have ht := latticeTheta_pos hr
  have hu := Real.rpow_pos_of_pos ht h
  have ha : 0 < Real.sqrt (r - 1) := by linarith [lattice_sqrt_gt_one hr]
  refine ⟨latticeTheta r ^ h * Real.sqrt (r - 1) /
    ((r + r ^ (-h)) * (1 + r ^ (-h))), by positivity, ?_⟩
  rw [latticeOffset_spec hr]
  unfold latticeProfile
  rw [Real.rpow_add ht, Real.rpow_one, show -(h + 1) = -h - 1 by ring,
    Real.rpow_sub hr₀, Real.rpow_one]
  exact lattice_step_algebra hr₀ hz (Real.sq_sqrt (by linarith : 0 ≤ r - 1))
    (latticeTheta r ^ h)

theorem latticeProfile_step_up {r h : ℝ} (hr : 2 < r) (hh : h < latticeOffset r) :
    latticeProfile r h < latticeProfile r (h + 1) := by
  obtain ⟨c, hc, he⟩ := lattice_step_factor hr h
  apply sub_pos.mp
  rw [he]
  exact mul_pos hc (sub_pos.mpr
    (Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < r) (neg_lt_neg hh)))

theorem latticeProfile_step_down {r h : ℝ} (hr : 2 < r) (hh : latticeOffset r < h) :
    latticeProfile r (h + 1) < latticeProfile r h := by
  obtain ⟨c, hc, he⟩ := lattice_step_factor hr h
  apply sub_neg.mp
  rw [he]
  exact mul_neg_of_pos_of_neg hc (sub_neg.mpr
    (Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < r) (neg_lt_neg hh)))

theorem latticeProfile_step_tie {r : ℝ} (hr : 2 < r) :
    latticeProfile r (latticeOffset r + 1) = latticeProfile r (latticeOffset r) := by
  obtain ⟨_, _, he⟩ := lattice_step_factor hr (latticeOffset r)
  apply sub_eq_zero.mp
  rw [he, sub_self, mul_zero]

/- Transfer adjacent comparisons to any two integer indices, including negative ones. -/
private lemma lattice_steps_le (f : ℤ → ℝ) (i : ℤ) (d : ℕ)
    (step : ∀ k : ℤ, i ≤ k → k < i + (d : ℤ) → f k < f (k + 1)) :
    f i ≤ f (i + (d : ℤ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hpre := ih (fun k hk hl => step k hk (by omega))
    have hlast := step (i + (d : ℤ)) (by omega) (by omega)
    simpa only [Nat.cast_succ, add_assoc] using hpre.trans hlast.le

private lemma lattice_steps_lt (f : ℤ → ℝ) {i j : ℤ} (h : i < j)
    (step : ∀ k : ℤ, i ≤ k → k < j → f k < f (k + 1)) :
    f i < f j := by
  let d := (j - (i + 1)).toNat
  have hd : i + 1 + (d : ℤ) = j := by dsimp [d]; omega
  have htail := lattice_steps_le f (i + 1) d (fun k hk hl => step k (by omega) (by omega))
  rw [hd] at htail
  exact (step i le_rfl h).trans_le htail

private lemma latticeValue_succ (r x : ℝ) (k : ℤ) :
    latticeValue r x (k + 1) = latticeProfile r ((k : ℝ) - x + 1) := by
  unfold latticeValue
  rw [Int.cast_add, Int.cast_one, show (k : ℝ) + 1 - x = (k : ℝ) - x + 1 by ring]

private lemma latticeValue_up {r x : ℝ} {k : ℤ} (hr : 2 < r)
    (hk : k < latticeOrder r x) : latticeValue r x k < latticeValue r x (k + 1) := by
  have h : (k : ℝ) < x + latticeOffset r := Int.lt_ceil.mp hk
  rw [latticeValue_succ]
  exact latticeProfile_step_up (h := (k : ℝ) - x) hr (by linarith)

private lemma latticeValue_down {r x : ℝ} {i j : ℤ} (hr : 2 < r)
    (hi : x + latticeOffset r < (i : ℝ)) (hij : i < j) :
    latticeValue r x j < latticeValue r x i := by
  apply neg_lt_neg_iff.mp
  refine lattice_steps_lt (fun k => -latticeValue r x k) hij ?_
  intro k hk _
  have hik : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  apply neg_lt_neg
  rw [latticeValue_succ]
  exact latticeProfile_step_down (h := (k : ℝ) - x) hr (by linarith)

theorem latticeValue_tie {r x : ℝ} {k : ℤ} (hr : 2 < r)
    (hk : x + latticeOffset r = (k : ℝ)) :
    latticeValue r x (k + 1) = latticeValue r x k := by
  rw [latticeValue_succ, latticeValue, show (k : ℝ) - x = latticeOffset r by linarith]
  exact latticeProfile_step_tie hr

private lemma latticeValue_cases {r : ℝ} (hr : 2 < r) (x : ℝ) (k : ℤ) :
    latticeValue r x k < latticePeak r x ∨ k = latticeOrder r x ∨
      (k = latticeOrder r x + 1 ∧ x + latticeOffset r = (latticeOrder r x : ℝ)) := by
  rcases lt_trichotomy k (latticeOrder r x) with hl | he | hg
  · exact Or.inl (lattice_steps_lt (latticeValue r x) hl
      (fun j _ hj => latticeValue_up hr hj))
  · exact Or.inr (Or.inl he)
  · have hc : x + latticeOffset r ≤ (latticeOrder r x : ℝ) := Int.le_ceil _
    rcases lt_or_eq_of_le hc with hs | ht
    · exact Or.inl (latticeValue_down hr hs hg)
    · by_cases hk : k = latticeOrder r x + 1
      · exact Or.inr (Or.inr ⟨hk, ht⟩)
      · have hnext : x + latticeOffset r < ((latticeOrder r x + 1 : ℤ) : ℝ) := by
          rw [Int.cast_add, Int.cast_one]
          linarith
        have hstrict := latticeValue_down hr hnext (show latticeOrder r x + 1 < k by omega)
        rw [latticeValue_tie hr ht] at hstrict
        exact Or.inl hstrict

/-- The complete list of maximizing indices, including the adjacent tie. -/
theorem latticeValue_eq_peak_iff {r : ℝ} (hr : 2 < r) (x : ℝ) (k : ℤ) :
    latticeValue r x k = latticePeak r x ↔ k = latticeOrder r x ∨
      (k = latticeOrder r x + 1 ∧ x + latticeOffset r = (latticeOrder r x : ℝ)) := by
  constructor
  · intro he
    rcases latticeValue_cases hr x k with hlt | h
    · exact False.elim (hlt.ne he)
    · exact h
  · rintro (rfl | ⟨rfl, ht⟩)
    · rfl
    · exact latticeValue_tie hr ht

theorem latticeValue_le_peak {r : ℝ} (hr : 2 < r) (x : ℝ) (k : ℤ) :
    latticeValue r x k ≤ latticePeak r x := by
  rcases latticeValue_cases hr x k with hlt | h
  · exact hlt.le
  · exact ((latticeValue_eq_peak_iff hr x k).mpr h).le

/-- Every maximizing offset is in the same closed interval of length one. -/
theorem latticeValue_maximizer_bounds {r x : ℝ} {k : ℤ} (hr : 2 < r)
    (hk : latticeValue r x k = latticePeak r x) :
    latticeOffset r ≤ (k : ℝ) - x ∧ (k : ℝ) - x ≤ latticeOffset r + 1 := by
  rcases (latticeValue_eq_peak_iff hr x k).mp hk with he | ⟨he, ht⟩
  · have hc : x + latticeOffset r ≤ (latticeOrder r x : ℝ) := Int.le_ceil _
    have hd : (latticeOrder r x : ℝ) < x + latticeOffset r + 1 :=
      Int.ceil_lt_add_one (x + latticeOffset r)
    rw [he]
    constructor <;> linarith
  · rw [he, Int.cast_add, Int.cast_one]
    constructor <;> linarith

/-- The ceiling formula attains the maximum over the entire integer lattice. -/
theorem latticePeak_isGreatest {r : ℝ} (hr : 2 < r) (x : ℝ) :
    IsGreatest (Set.range (latticeValue r x)) (latticePeak r x) := by
  refine ⟨⟨latticeOrder r x, rfl⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact latticeValue_le_peak hr x k

theorem latticePeak_tie_iff {r : ℝ} (hr : 2 < r) (x : ℝ) :
    latticeValue r x (latticeOrder r x + 1) = latticePeak r x ↔
      ∃ z : ℤ, x + latticeOffset r = (z : ℝ) := by
  rw [latticeValue_eq_peak_iff hr]
  constructor
  · rintro (h | ⟨_, ht⟩)
    · exfalso
      omega
    · exact ⟨latticeOrder r x, ht⟩
  · rintro ⟨z, hz⟩
    right
    refine ⟨rfl, ?_⟩
    unfold latticeOrder
    rw [hz, Int.ceil_intCast]

theorem latticeOrder_add_intCast (r x : ℝ) (m : ℤ) :
    latticeOrder r (x + (m : ℝ)) = latticeOrder r x + m := by
  unfold latticeOrder
  rw [show x + (m : ℝ) + latticeOffset r = x + latticeOffset r + (m : ℝ) by ring,
    Int.ceil_add_intCast]

theorem latticePeak_add_intCast (r x : ℝ) (m : ℤ) :
    latticePeak r (x + (m : ℝ)) = latticePeak r x := by
  unfold latticePeak
  rw [latticeOrder_add_intCast]
  unfold latticeValue
  rw [Int.cast_add, show (latticeOrder r x : ℝ) + m - (x + m) =
    (latticeOrder r x : ℝ) - x by ring]

theorem latticePeak_periodic (r : ℝ) : Function.Periodic (latticePeak r) 1 := by
  intro x
  simpa only [Int.cast_one] using latticePeak_add_intCast r x 1

/- Geometric tail estimates and bounds uniform in the phase. -/
theorem latticeProfile_pos {r : ℝ} (hr : 2 < r) (h : ℝ) :
    0 < latticeProfile r h := by
  have hz := Real.rpow_pos_of_pos (by linarith : 0 < r) (-h)
  unfold latticeProfile
  exact div_pos (Real.rpow_pos_of_pos (latticeTheta_pos hr) h) (by linarith)

theorem latticePeak_pos {r : ℝ} (hr : 2 < r) (x : ℝ) : 0 < latticePeak r x :=
  latticeProfile_pos hr ((latticeOrder r x : ℝ) - x)

theorem latticeProfile_le_right {r : ℝ} (hr : 2 < r) (h : ℝ) :
    latticeProfile r h ≤ latticeTheta r ^ h := by
  have hz := Real.rpow_pos_of_pos (by linarith : 0 < r) (-h)
  unfold latticeProfile
  exact div_le_self (Real.rpow_pos_of_pos (latticeTheta_pos hr) h).le (by linarith)

theorem latticeProfile_le_left {r : ℝ} (hr : 2 < r) (h : ℝ) :
    latticeProfile r h ≤ (r * latticeTheta r) ^ h := by
  have hr₀ : 0 < r := by linarith
  have ht := latticeTheta_pos hr
  have hz := Real.rpow_pos_of_pos hr₀ (-h)
  calc
    latticeProfile r h ≤ latticeTheta r ^ h / r ^ (-h) :=
      div_le_div_of_nonneg_left (Real.rpow_pos_of_pos ht h).le hz
        (by linarith : r ^ (-h) ≤ 1 + r ^ (-h))
    _ = (r * latticeTheta r) ^ h := by
      rw [Real.rpow_neg hr₀.le, div_inv_eq_mul, Real.mul_rpow hr₀.le ht.le, mul_comm]

theorem latticeProfile_le_one {r : ℝ} (hr : 2 < r) (h : ℝ) :
    latticeProfile r h ≤ 1 := by
  rcases le_total 0 h with hh | hh
  · calc
      latticeProfile r h ≤ latticeTheta r ^ h := latticeProfile_le_right hr h
      _ ≤ latticeTheta r ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (latticeTheta_pos hr) (latticeTheta_lt_one hr).le hh
      _ = 1 := Real.rpow_zero _
  · have hr₀ : 0 < r := by linarith
    have hbase : 1 ≤ r * latticeTheta r := by
      rw [latticeTheta, mul_div_cancel₀ _ hr₀.ne']
      exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    calc
      latticeProfile r h ≤ (r * latticeTheta r) ^ h := latticeProfile_le_left hr h
      _ ≤ (r * latticeTheta r) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase hh
      _ = 1 := Real.rpow_zero _

private lemma latticeProfile_lower {r h : ℝ} (hr : 2 < r) (h₀ : 0 ≤ h) (h₁ : h ≤ 1) :
    latticeTheta r / 2 ≤ latticeProfile r h := by
  have ht := latticeTheta_pos hr
  have hnum : latticeTheta r ≤ latticeTheta r ^ h := by
    calc
      latticeTheta r = latticeTheta r ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ latticeTheta r ^ h :=
        Real.rpow_le_rpow_of_exponent_ge ht (latticeTheta_lt_one hr).le h₁
  have hz : r ^ (-h) ≤ 1 := by
    calc
      r ^ (-h) ≤ r ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ r) (by linarith)
      _ = 1 := Real.rpow_zero _
  have hp := Real.rpow_pos_of_pos (by linarith : 0 < r) (-h)
  unfold latticeProfile
  calc
    latticeTheta r / 2 ≤ latticeTheta r ^ h / 2 := div_le_div_of_nonneg_right hnum (by norm_num)
    _ ≤ _ := div_le_div_of_nonneg_left (Real.rpow_pos_of_pos ht h).le (by linarith) (by linarith)

theorem latticePeak_bounds {r : ℝ} (hr : 2 < r) (x : ℝ) :
    latticeTheta r / 2 ≤ latticePeak r x ∧ latticePeak r x ≤ 1 := by
  refine ⟨?_, latticeProfile_le_one hr ((latticeOrder r x : ℝ) - x)⟩
  have h₀ : 0 ≤ (⌈x⌉ : ℝ) - x := sub_nonneg.mpr (Int.le_ceil x)
  have h₁ : (⌈x⌉ : ℝ) - x ≤ 1 := by linarith [Int.ceil_lt_add_one x]
  exact (latticeProfile_lower hr h₀ h₁).trans (latticeValue_le_peak hr x ⌈x⌉)

end Virial.RandomMatching
