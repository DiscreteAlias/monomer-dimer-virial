import Virial.Grid

/-! The three parameterizations from checks/contours.py. The first
four pieces form a boundary. Piece four (numbering from zero) is the
vertical access segment, separately parameterized on [0,1]. -/
namespace Virial.Grid

structure Curve where
  start : Point
  step : Point
  circular : Bool

noncomputable def arc (t : ℝ) : ℂ :=
  (1 + t * Complex.I) / (1 - t * Complex.I)

noncomputable def Curve.atTime (s : Curve) (t : ℝ) : ℂ :=
  s.start.center + s.step.center * (if s.circular then arc t else (t:ℂ))

def Curve.speed (s : Curve) : ℕ :=
  (s.step.x.natAbs + s.step.y.natAbs) * if s.circular then 2 else 1

private theorem bottom (t : ℝ) : 1 ≤ ‖1 - (t:ℂ)*Complex.I‖ := by
  simpa using Complex.abs_re_le_norm (1 - (t:ℂ)*Complex.I)

private theorem bottom_ne (t : ℝ) : 1 - (t:ℂ)*Complex.I ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (bottom t))

theorem arc_speed (t u : ℝ) : ‖arc t - arc u‖ ≤ 2 * |t-u| := by
  have ht := bottom_ne t
  have hu := bottom_ne u
  have e : arc t - arc u =
      2*((t-u:ℝ):ℂ)*Complex.I/((1-t*Complex.I)*(1-u*Complex.I)) := by
    unfold arc
    push_cast
    rw [div_sub_div _ _ ht hu]
    congr 1
    ring
  rw [e, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one, Complex.norm_two]
  exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le (bottom t) (bottom u))

theorem step_norm (p : Point) : ‖p.center‖ ≤ val (p.x.natAbs+p.y.natAbs) := by
  have hr (x : ℤ) : |(x:ℝ)/Q| = val x.natAbs := by
    rw [abs_div, abs_of_pos scale_pos, val]
    congr 1
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg (by exact_mod_cast h : (0:ℝ) ≤ x), ← Int.cast_natCast,
        Int.ofNat_natAbs_of_nonneg h]
    rw [abs_of_nonpos (by exact_mod_cast h : (x:ℝ) ≤ 0), ← Int.cast_natCast,
      Int.ofNat_natAbs_of_nonpos h, Int.cast_neg]
  exact (Complex.norm_le_abs_re_add_abs_im p.center).trans_eq (by
    simp only [Point.center, hr, add_val])

theorem Curve.lipschitz (s : Curve) (t u : ℝ) :
    ‖s.atTime t - s.atTime u‖ ≤ val s.speed * |t-u| := by
  rw [atTime, atTime, add_sub_add_left_eq_sub, ← mul_sub, norm_mul]
  have hb : val s.speed = val (s.step.x.natAbs + s.step.y.natAbs) *
      (if s.circular then 2 else 1 : ℝ) := by
    unfold speed
    split <;> simp [val]
    ring
  rw [hb, mul_assoc]
  apply mul_le_mul (step_norm _) _ (norm_nonneg _) (nn _)
  split
  · exact arc_speed t u
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, one_mul]

/-- Six decimal places in the contour parameters. -/
def micro (x y : ℤ) : Point := ⟨x*10^12,y*10^12⟩

def fourCurve (i : ℕ) : Curve :=
  match i with
  | 0 => ⟨micro 2218000 210000, micro 0 (-94000), false⟩
  | 1 => ⟨micro 2218000 116000, micro 174000 0, false⟩
  | 2 => ⟨micro 2392000 116000, micro 0 94000, false⟩
  | 3 => ⟨micro 2392000 210000, micro (-174000) 0, false⟩
  | _ => ⟨micro 2305000 210000, micro 0 7790000, false⟩

def roundCurve (x y : ℤ) (i : ℕ) : Curve :=
  match i with
  | 0 => ⟨micro x y, micro 60000 0, true⟩
  | 1 => ⟨micro x y, micro 0 60000, true⟩
  | 2 => ⟨micro x y, micro (-60000) 0, true⟩
  | 3 => ⟨micro x y, micro 0 (-60000), true⟩
  | _ => ⟨micro x (y+60000), micro 0 (8000000-y-60000), false⟩

def liftCurve := roundCurve 2304846 159094
def fiveCurve := roundCurve 2881293 211385

end Virial.Grid
