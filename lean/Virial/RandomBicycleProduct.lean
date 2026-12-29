import Virial.RandomBicycleFilter

/-!
# The third difference and up to two free paths

An absent path is represented by the unit series. The bound on a
product costs only a single linear factor in the target order.
-/
noncomputable section
open Finset
open PowerSeries (X)
namespace Virial.RandomMatching.Bicycle

variable {r A B : ℝ}

def Envelope (r A : ℝ) (f : Series) := ∀ n, |term n f| ≤ A * r^n

theorem product_bound {f g : Series} (hf : Envelope r A f) (hg : Envelope r B g) (n : ℕ) :
    |term n (f*g)| ≤ (n+1:ℝ) * (A*B) * r^n := by
  rw [term,PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range (n+1), A*B*r^n := by
      refine sum_le_sum fun i hi => ?_
      have hil : i ≤ n := mem_range_succ_iff.mp hi
      change |term i f * term (n-i) g| ≤ _
      rw [abs_mul]
      have hp : 0 ≤ A * r^i := (abs_nonneg _).trans (hf i)
      refine (mul_le_mul (hf i) (hg (n-i)) (abs_nonneg _) hp).trans_eq ?_
      rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le hil]
    _ = _ := by simp [mul_assoc]

theorem third_difference {f g : Series} (hr : 1 ≤ r) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : Envelope r A (diff*f)) (hg : Envelope r B (diff*g)) (n : ℕ) :
    |term n (diff^3 * (f*g))| ≤ 65 * (n+1:ℝ) * (A*B) * r^n := by
  have hr0 : 0 ≤ r := by linarith
  rw [show diff^3 * (f*g) = diff * ((diff*f)*(diff*g)) by ring, diff_term]
  have he : ∀ i ≤ n, |term i ((diff*f)*(diff*g))| ≤ (n+1:ℝ) * (A*B) * r^n := by
    intro i hi
    have hc : (i:ℝ) ≤ n := by exact_mod_cast hi
    refine (product_bound hf hg i).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (pow_le_pow_right₀ hr hi) (by positivity) (by positivity)
  have h1 := he n le_rfl
  have h2 : |(if 2 ≤ n then term (n-2) ((diff*f)*(diff*g)) else 0)| ≤
      (n+1:ℝ) * (A*B) * r^n := by
    split
    · exact he _ (Nat.sub_le _ _)
    · rw [abs_zero]
      positivity
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

structure Segment (r B : ℝ) where
  series : Series
  repeats : ℕ
  bound : Envelope r (65 * B * (1/2:ℝ)^repeats) (diff*series)

def Segment.path {K : ℕ → ℝ} (hr : 6 ≤ r) (h : PathBound r B K) (a : ℕ) : Segment r B :=
  ⟨stretch K a, a, path_difference hr h a⟩

def Segment.empty (hr : 1 ≤ r) (hb : 1 ≤ B) : Segment r B where
  series := 1
  repeats := 0
  bound := by
    intro n
    have h0 : 0 ≤ B := by linarith
    have h1 := one_le_pow₀ hr (n := n)
    have h2 : 65 ≤ 65 * B * (1/2:ℝ)^0 * r^n := by
      rw [pow_zero,mul_one]
      exact (show 65 ≤ 65 * B by linarith).trans (le_mul_of_one_le_right (by positivity) h1)
    refine le_trans ?_ h2
    rw [diff_term]
    simp only [term,PowerSeries.coeff_one]
    split_ifs <;> norm_num

/-- A fixed repetition vector. The shift h records the common edges.
The shift c records their additional uses in the cycle denominators. -/
def contribution (t h c : ℕ) (f g : Segment r B) :=
  term t (X^(h+c) * (diff^3 * (f.series*g.series)))

theorem contribution_bound (hr : 6 ≤ r) (hb : 1 ≤ B) (f g : Segment r B)
    {m t h c : ℕ} (hm : m ≤ c + f.repeats + g.repeats) :
    |contribution t h c f g| * r^h ≤
      65^3 * B^2 * (t+1:ℝ) * r^t * (1/2:ℝ)^m := by
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hb0 : 0 ≤ B := by linarith
  rw [contribution,term,PowerSeries.coeff_X_pow_mul']
  split
  · next he =>
    let j := t-(h+c)
    have ht : j + h + c = t := by unfold j; omega
    have hj : (j:ℝ) ≤ t := by exact_mod_cast (show j ≤ t by omega)
    have hpow : r^j*r^h ≤ r^t*(1/2:ℝ)^c := by
      rw [← pow_add]
      calc
        _ = r^(j+h)*1 := by ring
        _ ≤ r^(j+h)*(r*(1/2:ℝ))^c := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith))
          (by positivity)
        _ = _ := by rw [mul_pow,← mul_assoc,← pow_add,ht]
    have h3 := third_difference (A := 65*B*(1/2:ℝ)^f.repeats) (B := 65*B*(1/2:ℝ)^g.repeats)
      hr1 (by positivity) (by positivity) f.bound g.bound j
    refine (mul_le_mul_of_nonneg_right h3 (pow_nonneg hr0 h)).trans ?_
    calc
      _ = 65^3 * B^2 * (j+1:ℝ) * (r^j*r^h) * ((1/2:ℝ)^f.repeats*(1/2:ℝ)^g.repeats) := by ring
      _ ≤ 65^3 * B^2 * (t+1:ℝ) * (r^t*(1/2:ℝ)^c) * ((1/2:ℝ)^f.repeats*(1/2:ℝ)^g.repeats) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hpow (by positivity)
          (by positivity)) (by positivity)
      _ = 65^3 * B^2 * (t+1:ℝ) * r^t * (1/2:ℝ)^(c+f.repeats+g.repeats) := by
        rw [pow_add,pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) (by positivity)
  · rw [abs_zero,zero_mul]
    positivity

end Virial.RandomMatching.Bicycle
