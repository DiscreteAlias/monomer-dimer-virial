import Virial.RandomBicycleRelative
import Virial.RandomBicycleConcentration

/-! The mask and rematch contribution for a designation.
The actual deletion count is the floor and the collision exponent
is retained until the initial lift is averaged. -/
noncomputable section
namespace Virial.RandomMatching.Bicycle
open Inverse.Noise

variable {N k g f h : ℕ}

def poolPrice (N : ℕ) : ℝ := 1/(50*(216*N))

def portion (N g h : ℕ) := keep^g * poolPrice N ^ h

theorem portion_nonneg (N g h : ℕ) : 0 ≤ portion N g h := by
  unfold portion poolPrice keep
  positivity

theorem deleted_round (N : ℕ) :
    |(removed (sheets N) 9 keep : ℝ) - (216*N:ℝ)/50| ≤ 1 := by
  have he : (1-keep) * ((sheets N*9 : ℕ):ℝ) = 216*N/50 := by
    unfold sheets keep
    push_cast
    ring
  rw [removed,he,abs_le]
  exact ⟨by linarith [Nat.lt_floor_add_one ((216:ℝ)*N/50)],
    by linarith [Nat.floor_le (show 0 ≤ (216:ℝ)*N/50 by positivity)]⟩

private theorem ideal_portion (hn : 0 < N) (hf : f ≤ 2*h) (g : ℕ) :
    ((216*(N:ℝ)*keep)^g * (216*(N:ℝ)/50)^f) /
      ((216*(N:ℝ))^(g+f)*(216*(N:ℝ)/50)^h) =
    portion N g h * 50^(2*h-f) := by
  have hx : (216:ℝ)*N ≠ 0 := by positivity
  have he : (50:ℝ)^(2*h-f) = 50^(2*h)/50^f := by
    rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel hf]
  rw [portion,poolPrice,pow_add,mul_pow,div_pow,div_pow,div_pow,mul_pow,
    one_pow,he,
    Nat.mul_comm 2 h,pow_mul]
  field_simp
  <;> ring
  rw [show (10800:ℝ) = 50*216 by norm_num,mul_pow]
  simp only [mul_assoc]

private theorem ratio {a b x y z : ℝ} (ha : Near (4*z) a x) (hb : Near (4*z) b y)
    (hz : 0 ≤ z) (hu : z ≤ 1/196) (hp : 0 ≤ b) :
    Near (9*z) (a*b) (x*y) :=
  ha.times hb (by positivity) hp (by nlinarith)

theorem chance_estimate (hn : 2*k < N) (hs : 196*(k:ℝ)^2 ≤ N)
    (hg : g+h ≤ k) (hf : f ≤ 2*h) :
    Near (32 * loss k N)
      (chance (sheets N*9) (removed (sheets N) 9 keep) g f h)
      (portion N g h * 50^(2*h-f)) := by
  let M := sheets N*9
  let m := removed (sheets N) 9 keep
  have hM : (M:ℝ) = 216*N := by unfold M sheets; push_cast; ring
  have hr : |(m:ℝ)-216*N/50| ≤ 1 := deleted_round N
  obtain ⟨hl,hu⟩ := abs_le.mp hr
  have hn0 : 0 < N := by omega
  have hp : (1:ℝ) ≤ N := by exact_mod_cast hn0
  have hm : m ≤ M := removed_le _ _ keep_pos.le
  have h1 : N ≤ m := by exact_mod_cast (show (N:ℝ) ≤ m by linarith)
  have h2 : N ≤ M-m := by
    have hh : (N:ℝ) + m ≤ M := by linarith
    have : N + m ≤ M := by exact_mod_cast hh
    omega
  have h3 : |((M-m:ℕ):ℝ)-216*(N:ℝ)*keep| ≤ 1 := by
    rw [Nat.cast_sub hm,keep,abs_le]
    constructor <;> linarith
  have hu' := loss_small hn0 hs
  have hz := loss_nonneg k N
  have h4 : Near (4*loss k N) ((M-m).descFactorial g : ℝ) ((216*(N:ℝ)*keep)^g) :=
    ⟨by unfold keep; positivity,fall_bound (by unfold keep; linarith) h3 (by omega) hn hs⟩
  have h5 (j : ℕ) (hj : j ≤ 2*k) :
      Near (4*loss k N) (m.descFactorial j:ℝ) ((216*(N:ℝ)/50)^j) :=
    ⟨by positivity,fall_bound (by linarith) hr hj hn hs⟩
  have h6 : Near (4*loss k N) (M.descFactorial (g+f):ℝ) ((216*(N:ℝ))^(g+f)) :=
    ⟨by positivity,fall_bound (by linarith) (by rw [hM]; norm_num) (by omega) hn hs⟩
  have ha := ratio h4 (h5 f (by omega)) hz hu' (by positivity)
  have hb := ratio h6 (h5 h (by omega)) hz hu' (by positivity)
  have hc := hb.inverse (by positivity) (by linarith)
  rw [chance_eq hm (by omega) (by omega),← ideal_portion hn0 hf]
  simp only [div_eq_mul_inv] at ha hc ⊢
  exact ha.times hc (by positivity) (by positivity) (by nlinarith)

end Virial.RandomMatching.Bicycle
