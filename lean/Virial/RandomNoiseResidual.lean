import Virial.RandomNoiseSizes
import Virial.RandomNoiseNorm

/-! Compare incidence counts before dividing by the random class sizes. Row sums recover the pooled column and reversibility recovers the pooled row. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r d : ℕ} {u : Stub n r → Fin d} {a A z : ℝ}
  {σ : Pairing n r} {D : EdgeSet n r}

def residual (u : Stub n r → Fin d) (σ : Pairing n r) (D : EdgeSet n r) (a : ℝ)
    (i j : Fin (d+1)) :=
  incidence (markLabel u σ D) i j - pop (markLabel u σ D) i * ideal u a i j

theorem sub_triangle (x y : ℝ) : |x-y| ≤ |x| + |y| := by
  simpa using abs_sub_le x 0 y

namespace Stable
variable (h : Stable u σ D a A z)
include h

theorem residual_sum (i : Fin (d+1)) : ∑ j, residual u σ D a i j = 0 := by
  unfold residual
  rw [sum_sub_distrib,← mul_sum,row_sum _ h.deg,ideal_rows u h.base h.deg]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [mul_comm]
  · simp only [Fin.succ_ne_zero,if_false,active,pop_succ,← h.absent]
    split
    · next hi => simp [hi]
    · ring

theorem residual_zero {i : Fin (d+1)} {b : ℝ}
    (g : ∀ j : Fin d, |residual u σ D a i j.succ| ≤ b) :
    |residual u σ D a i 0| ≤ d*b := by
  have hs := h.residual_sum i
  rw [Fin.sum_univ_succ] at hs
  rw [eq_neg_of_add_eq_zero_left hs,abs_neg]
  exact (abs_sum_le_sum_abs _ _).trans (by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun j _ => g j))

theorem inner (i j : Fin d) :
    |residual u σ D a i.succ j.succ| ≤ (1+(r:ℝ))*z := by
  have eq : residual u σ D a i.succ j.succ =
      (incidence (markLabel u σ D) i.succ j.succ - a^2 * incidence u i j) -
      (pop (markLabel u σ D) i.succ - a*pop u i) * ideal u a i.succ j.succ := by
    rw [residual,(ideal_value h.deg u a).2.2.2,← flow u h.deg i j]
    ring
  rw [eq]
  refine (sub_triangle _ _).trans ((add_le_add (h.pairs i j) ?_).trans_eq
    (show z+z*r = (1+(r:ℝ))*z by ring))
  rw [abs_mul]
  exact mul_le_mul (h.singles i) (ideal_norm u h.base h.deg h.retain h.upper _ _)
    (abs_nonneg _) (zero_le_one.trans h.unit)

theorem paired (j : Fin d) :
    a * pop u j * ideal u a j.succ 0 =
      (1-a)*((n:ℝ)*r)*ideal u a 0 j.succ := by
  have hn := h.base
  have hr : 0 < r := by have := h.deg; omega
  rw [(ideal_value h.deg u a).2.2.1,(ideal_value h.deg u a).2.1]
  unfold active freq
  split
  · next hj => simp [hj]
  · field_simp

def coeff (d r : ℕ) := (d:ℝ)*(1+r)+2*r

theorem outer (j : Fin d) : |residual u σ D a 0 j.succ| ≤ coeff d r * z := by
  have he : residual u σ D a 0 j.succ = residual u σ D a j.succ 0 +
      (pop (markLabel u σ D) j.succ - a*pop u j) * ideal u a j.succ 0 -
      (pop (markLabel u σ D) 0 - (1-a)*((n:ℝ)*r)) * ideal u a 0 j.succ := by
    unfold residual
    rw [reflect _ 0 j.succ]
    linarith only [h.paired j]
  have hz := zero_le_one.trans h.unit
  have hx := h.residual_zero (h.inner j)
  have ht := mul_le_mul (h.singles j) (ideal_norm u h.base h.deg h.retain h.upper j.succ 0)
    (abs_nonneg _) hz
  have hg := mul_le_mul h.error (ideal_norm u h.base h.deg h.retain h.upper 0 j.succ)
    (abs_nonneg _) hz
  rw [he]
  refine (sub_triangle _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul]
  unfold coeff
  linarith only [hx,ht,hg]

def loss (d r : ℕ) (A : ℝ) := A*((d:ℝ)+1)*(coeff d r + (1+r))

theorem bound (i j : Fin (d+1)) :
    |residual u σ D a i j| ≤ ((d:ℝ)+1)*(coeff d r + (1+r))*z := by
  have hz := zero_le_one.trans h.unit
  have hc : 0 ≤ coeff d r := by unfold coeff; positivity
  have ht (k : Fin d) : |residual u σ D a i k.succ| ≤ (coeff d r + (1+r))*z := by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (h.outer k).trans (by gcongr; linarith)
    · exact (h.inner i k).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) hz)
  rw [mul_assoc]
  refine Fin.cases ?_ (fun j => ?_) j
  · exact (h.residual_zero ht).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (by positivity))
  · exact (ht j).trans (le_mul_of_one_le_left (by positivity) (by simp))

theorem close : Close (loss d r A * z / n) r (table (markLabel u σ D)) (ideal u a) := by
  refine ⟨table_norm _ h.deg,ideal_norm _ h.base h.deg h.retain h.upper,?_⟩
  intro i j
  let f := markLabel u σ D
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr h.base
  have ha := h.big
  have hz := zero_le_one.trans h.unit
  have hl : 0 ≤ loss d r A := by unfold loss coeff; positivity
  by_cases hi : pop f i = 0
  · have hi' : ideal u a i j = 0 := by
      revert hi
      refine Fin.cases (fun hi => ?_) (fun k hi => ?_) i
      · have hx := h.pool_size
        change 2*(n:ℝ) ≤ A*pop f 0 at hx
        rw [hi,mul_zero] at hx
        linarith
      · have he := (h.absent k).mp hi
        refine Fin.cases ?_ (fun l => ?_) j
        · rw [(ideal_value h.deg u a).2.2.1]; simp [active,he]
        · rw [(ideal_value h.deg u a).2.2.2,table_value,he,div_zero,mul_zero]
    change |table f i j - _| ≤ _
    rw [table_value,hi,div_zero,hi',sub_zero,abs_zero]
    positivity
  have hs : (n:ℝ) ≤ A*pop f i := by
    have hh : 0 < pop f i := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hi)
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp hh)
    rw [← (mem_filter.mp hx).2]
    exact (show (n:ℝ) ≤ 2*n by linarith).trans (h.classes x)
  rw [le_div_iff₀ hn,mul_comm]
  refine (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  have he : |residual u σ D a i j| = pop f i * |table f i j - ideal u a i j| := by
    rw [← abs_of_nonneg (show 0 ≤ pop f i from Nat.cast_nonneg _),← abs_mul,mul_sub,flow f h.deg]
    rfl
  change A*(pop f i * |table f i j - ideal u a i j|) ≤ _
  rw [← he]
  exact (mul_le_mul_of_nonneg_left (h.bound i j) ha.le).trans_eq (by unfold loss; ring)

end Stable

end Virial.RandomMatching.Inverse.Noise
