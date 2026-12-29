import Virial.RandomNoiseCovariance
import Virial.RandomNoiseRoot
import Virial.RandomNoiseCenter
import Virial.RandomNoisePerturb
import Virial.RandomNoisePool
import Virial.RandomNoiseGrowth
import Virial.RandomNoiseCondition

/-! Row sums and reversibility of the empirical turn counts. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r d : ℕ} (u : Stub n r → Fin d)

theorem total_pop : ∑ i, pop u i = (n:ℝ)*r := by
  have h (i) : pop u i = ∑ x, if u x = i then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
  simp_rw [h]
  rw [sum_comm]
  simp [Stub]

theorem incidence_sum (i j : Fin d) :
    incidence u i j = ∑ x : Turn n r, if u (enter x) = i ∧ u (leave x) = j then (1:ℝ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem reflect (i j : Fin d) : incidence u i j = incidence u j i := by
  rw [incidence_sum,incidence_sum,← Equiv.sum_comp (flipping n r)]
  refine sum_congr rfl fun x _ => ?_
  change (if u (leave x) = i ∧ u (enter x) = j then (1:ℝ) else 0) = _
  rw [and_comm]

theorem table_value (i j : Fin d) : table u i j = incidence u i j / pop u i := by
  rw [table,Matrix.mul_apply,incidence_sum,Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  by_cases hi : u (enter x) = i <;> by_cases hj : u (leave x) = j <;>
    simp [dest,source,hi,hj,eq_comm,one_div]

def extra (r : ℕ) := (r:ℝ)-1

theorem row_sum (hr : 3 ≤ r) (i : Fin d) :
    ∑ j, incidence u i j = extra r * pop u i := by
  let e : Turn n r ≃ Σ x : Stub n r, {z : Fin r // x.2 ≠ z} :=
    ⟨fun t => ⟨enter t,t.2.val.2,t.2.property⟩,
      fun t => (t.1.1,⟨(t.1.2,t.2.val),t.2.property⟩),fun _ => rfl,fun _ => rfl⟩
  have h (x : Stub n r) : (Fintype.card {z : Fin r // x.2 ≠ z}:ℝ) = extra r := by
    rw [Fintype.card_subtype,show univ.filter (fun z : Fin r => x.2 ≠ z) = univ.erase x.2 by
      ext; simp [ne_comm],card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,extra]
  simp_rw [incidence_sum]
  rw [sum_comm,← Equiv.sum_comp e.symm,Fintype.sum_sigma]
  have h₁ (x : Stub n r) (z : {z : Fin r // x.2 ≠ z}) :
      (∑ j, if u (enter (e.symm ⟨x,z⟩)) = i ∧ u (leave (e.symm ⟨x,z⟩)) = j
        then (1:ℝ) else 0) = if u x = i then 1 else 0 := by
    by_cases hx : u x = i <;> simp [e,enter,hx]
  simp only [h₁,sum_const,card_univ,nsmul_eq_mul,h,← mul_sum]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem incidence_bounds (hr : 3 ≤ r) (i j : Fin d) :
    0 ≤ incidence u i j ∧ incidence u i j ≤ extra r * pop u i := by
  refine ⟨Nat.cast_nonneg _,?_⟩
  rw [← row_sum u hr]
  exact single_le_sum (f := incidence u i) (fun _ _ => Nat.cast_nonneg _) (mem_univ _)

end Virial.RandomMatching.Inverse.Noise
end

/-! Stationary projection of a block turn matrix. Empty rows and columns
are kept as zeros so the same label space can be used after pooling. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Matrix
variable {n r d : ℕ} (u : Stub n r → Fin d)

def active (i : Fin d) : ℝ := if pop u i = 0 then 0 else 1
def freq (i : Fin d) : ℝ := pop u i / ((n:ℝ)*r)
def proj : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => active u i * freq u j

theorem freq_total (hn : 0 < n) (hr : 3 ≤ r) : ∑ i, freq u i = 1 := by
  have hx : 0 < r := by omega
  rw [show ∑ i, freq u i = (∑ i, pop u i)/((n:ℝ)*r) by rw [sum_div]; rfl,
    total_pop,div_self (by positivity)]

theorem active_freq (i : Fin d) : active u i * freq u i = freq u i := by
  unfold active freq
  split
  · next h => simp [h]
  · ring

theorem stationary (hn : 0 < n) (hr : 3 ≤ r) : Projector (proj u) := by
  constructor
  · ext i j
    simp only [Matrix.mul_apply,proj,Matrix.of_apply]
    calc
      _ = ∑ k, (active u i * freq u j) * freq u k := by
        refine sum_congr rfl fun k _ => ?_
        calc
          _ = (active u i * freq u j) * (active u k * freq u k) := by ring
          _ = _ := by rw [active_freq]
      _ = _ := by rw [← mul_sum,freq_total u hn hr,mul_one]
  · simp only [Matrix.trace,Matrix.diag_apply,proj,Matrix.of_apply,active_freq,freq_total u hn hr]

theorem row_zero (hr : 3 ≤ r) {i : Fin d} (h : pop u i = 0) (j : Fin d) :
    incidence u i j = 0 := by
  have he := incidence_bounds u hr i j
  rw [h,mul_zero] at he
  exact le_antisymm he.2 he.1

theorem flow (hr : 3 ≤ r) (i j : Fin d) : pop u i * table u i j = incidence u i j := by
  rw [table_value]
  by_cases h : pop u i = 0
  · rw [h,zero_mul,row_zero u hr h j]
  field_simp

theorem active_table (hr : 3 ≤ r) (i j : Fin d) :
    table u i j * active u j = table u i j := by
  unfold active
  split
  · next h => rw [table_value,reflect,row_zero u hr h,zero_div,zero_mul]
  · ring

theorem regular (hr : 3 ≤ r) : Regular (extra r) (proj u) (table u) := by
  constructor
  · ext i j
    simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,proj,Matrix.of_apply,freq]
    calc
      _ = ∑ k, active u i * (incidence u j k / ((n:ℝ)*r)) := by
        refine sum_congr rfl fun k _ => ?_
        rw [reflect u j k,← flow u hr k j]
        ring
      _ = _ := by rw [← mul_sum,← sum_div,row_sum u hr]; ring
  · ext i j
    simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,proj,Matrix.of_apply,
      ← mul_assoc,active_table u hr,← sum_mul]
    simp_rw [table_value]
    rw [← sum_div,row_sum u hr]
    by_cases h : pop u i = 0
    · simp [active,h]
    · simp only [active,if_neg h]; field_simp

end Virial.RandomMatching.Inverse.Noise
end

/-! Adding one pooled label. The centered matrix vanishes at the pooled
label and is scaled by retention everywhere else. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Matrix
variable {n r d : ℕ} {u : Stub n r → Fin d} {a : ℝ}

def withDummy (u : Stub n r → Fin d) (x : Stub n r) := (u x).succ

def lens (u : Stub n r → Fin d) (a : ℝ) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  Matrix.of fun i j =>
    (if i = 0 then 1 else active (withDummy u) i) *
      (if j = 0 then 1-a else a * freq (withDummy u) j)

def delta (u : Stub n r → Fin d) :=
  table (withDummy u) - extra r • proj (withDummy u)

def ideal (u : Stub n r → Fin d) (a : ℝ) :=
  a • delta u + extra r • lens u a

theorem pop_dummy (u : Stub n r → Fin d) : pop (withDummy u) 0 = 0 := by
  simp [pop,withDummy]

theorem pop_succ (u : Stub n r → Fin d) (i : Fin d) :
    pop (withDummy u) i.succ = pop u i := by simp [pop,withDummy]

theorem incid_succ (u : Stub n r → Fin d) (i j : Fin d) :
    incidence (withDummy u) i.succ j.succ = incidence u i j := by
  simp [incidence,jointGroup,withDummy]

theorem sum_freq (hn : 0 < n) (hr : 3 ≤ r) (u : Stub n r → Fin d) (a : ℝ) :
    ∑ j : Fin (d+1), (if j = 0 then 1-a else a * freq (withDummy u) j) = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [if_true,Fin.succ_ne_zero,if_false,← mul_sum]
  have h : ∑ i : Fin d, freq (withDummy u) i.succ = 1 := by
    simpa only [freq,pop_succ] using freq_total u hn hr
  rw [h]; ring

theorem lens_proj (hn : 0 < n) (hr : 3 ≤ r) (u : Stub n r → Fin d) (a : ℝ) :
    Projector (lens u a) := by
  let x := fun i => if i = (0 : Fin (d+1)) then 1 else active (withDummy u) i
  let y := fun j => if j = (0 : Fin (d+1)) then 1-a else a * freq (withDummy u) j
  have h (i) : x i * y i = y i := by
    by_cases hi : i = 0
    · simp [x,y,hi]
    simp only [x,y,if_neg hi]
    rw [mul_left_comm,active_freq]
  have ht : ∑ i, y i = 1 := sum_freq hn hr u a
  constructor
  · ext i j
    rw [Matrix.mul_apply]
    change ∑ k, x i*y k*(x k*y j) = x i*y j
    calc
      _ = ∑ k, x i*y j*(x k*y k) := sum_congr rfl fun _ _ => by ring
      _ = _ := by simp only [h,← mul_sum,ht,mul_one]
  · change ∑ i, x i * y i = 1
    simp only [h,ht]

theorem delta_zero (hr : 3 ≤ r) (u : Stub n r → Fin d) (i : Fin (d+1)) :
    delta u 0 i = 0 ∧ delta u i 0 = 0 := by
  simp only [delta,Matrix.sub_apply,Matrix.smul_apply,proj,Matrix.of_apply,
    active,freq,pop_dummy,if_true,zero_mul,zero_div,mul_zero,smul_zero,sub_zero,table_value,
    div_zero]
  simp [reflect (withDummy u) i 0,row_zero _ hr (pop_dummy u)]

theorem delta_orthogonal (hr : 3 ≤ r) (u : Stub n r → Fin d) (a : ℝ) :
    lens u a * delta u = 0 ∧ delta u * lens u a = 0 := by
  let f := withDummy u
  have he : ∀ i, ∑ j, delta u i j = 0 := by
    intro i
    simp only [delta,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,proj,Matrix.of_apply,
      table_value,sum_sub_distrib,← sum_div,row_sum _ hr,← mul_sum]
    by_cases h : pop (withDummy u) i = 0
    · simp [h,active]
    have h₁ : 0 < n := by
      by_contra! he
      obtain rfl : n = 0 := by omega
      simp [pop,Stub] at h
    rw [freq_total _ h₁ hr]
    simp only [active,if_neg h]
    field_simp
  have hh : ∀ j, ∑ i, freq f i * delta u i j = 0 := by
    intro j
    have he' : ∑ i, pop f i * delta u i j = 0 := by
      simp only [delta,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,proj,Matrix.of_apply,
        mul_sub,sum_sub_distrib,show withDummy u = f from rfl,flow f hr]
      have hpop (i) : pop f i * (extra r * (active f i * freq f j)) =
          pop f i * (extra r * freq f j) := by
        by_cases h : pop f i = 0 <;> simp [active,h]
      simp_rw [hpop]
      rw [← sum_mul,total_pop]
      simp_rw [fun i => reflect f i j]
      rw [row_sum f hr]
      by_cases hn : n = 0
      · subst n; simp [pop,Stub]
      have : 0 < r := by omega
      unfold freq
      field_simp
    simp only [freq,div_mul_eq_mul_div,← sum_div,he',zero_div]
  constructor
  · ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    let x := if i = 0 then 1 else active f i
    calc
      _ = ∑ k, (x*a)*(freq f k * delta u k j) := by
        refine sum_congr rfl fun k _ => ?_
        by_cases hk : k = 0
        · subst k; simp [(delta_zero hr u j).1]
        simp only [lens,Matrix.of_apply,if_neg hk,x,f]
        ring
      _ = _ := by rw [← mul_sum,hh,mul_zero]
  · ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    let y := if j = 0 then 1-a else a*freq f j
    calc
      _ = ∑ k, delta u i k * y := by
        refine sum_congr rfl fun k _ => ?_
        by_cases hk : k = 0
        · subst k; simp [(delta_zero hr u i).2]
        change delta u i k * ((if k = 0 then 1 else active f k)*y) = _
        rw [if_neg hk,← mul_assoc]
        have hx : delta u i k * active f k = delta u i k := by
          change (table f i k - extra r*(active f i * freq f k))*active f k =
            table f i k - extra r*(active f i * freq f k)
          rw [sub_mul,active_table f hr,mul_assoc,mul_assoc,mul_comm (freq f k),active_freq]
        rw [hx]
      _ = _ := by rw [← sum_mul,he,zero_mul]

end Virial.RandomMatching.Inverse.Noise
end

/-! Exact noise interpolation for the idealized transition matrices. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Matrix
variable {n r d : ℕ} {u v : Stub n r → Fin d}

theorem ideal_regular (hn : 0 < n) (hr : 3 ≤ r) (u : Stub n r → Fin d) (a : ℝ) :
    Regular (extra r) (lens u a) (ideal u a) := by
  obtain ⟨hl,hs⟩ := delta_orthogonal hr u a
  have h := (lens_proj hn hr u a).square
  constructor
  · rw [ideal,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,hl,h,smul_zero,zero_add]
  · rw [ideal,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,hs,h,smul_zero,zero_add]

theorem dummy_balance (h : ∀ i, pop u i = pop v i) :
    ∀ i, pop (withDummy u) i = pop (withDummy v) i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [pop_dummy,pop_dummy]
  rw [pop_succ,pop_succ,h]

theorem trace_ideal (hn : 0 < n) (hr : 3 ≤ r) (h : ∀ i, pop u i = pop v i)
    (a : ℝ) (k : ℕ) (hk : 0 < k) :
    ((ideal v a * ideal u a)^k).trace =
      (1-a^(2*k))*(extra r)^(2*k) + a^(2*k)*
      ((table (withDummy v)*table (withDummy u))^k).trace := by
  have hp : proj (withDummy u) = proj (withDummy v) := by
    ext i j; simp only [proj,Matrix.of_apply,active,freq,dummy_balance h]
  have hq : lens u a = lens v a := by
    ext i j; simp only [lens,Matrix.of_apply,active,freq,dummy_balance h]
  refine interpolation (stationary _ hn hr) (lens_proj hn hr v a)
    (regular (withDummy v) hr) ?_ (ideal_regular hn hr v a) ?_ ?_ ?_ k hk
  · rw [← hp]; exact regular _ hr
  · rw [← hq]; exact ideal_regular hn hr u a
  · rw [ideal,add_sub_cancel_right]; rfl
  · rw [← hp,← hq,ideal,add_sub_cancel_right]; rfl

theorem ideal_value (hr : 3 ≤ r) (u : Stub n r → Fin d) (a : ℝ) :
    ideal u a 0 0 = extra r * (1-a) ∧
    (∀ j : Fin d, ideal u a 0 j.succ = extra r * (a * freq u j)) ∧
    (∀ i : Fin d, ideal u a i.succ 0 = extra r * (active u i * (1-a))) ∧
    (∀ i j : Fin d, ideal u a i.succ j.succ = a * table u i j) := by
  simp only [ideal,delta,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    table_value,lens,proj,Matrix.of_apply,active,freq,pop_dummy,pop_succ,incid_succ,
    Fin.succ_ne_zero,if_true,if_false,zero_div,zero_mul,mul_zero,div_zero,one_mul,
    sub_zero,zero_add]
  simp only [reflect (withDummy u) _ 0,row_zero _ hr (pop_dummy u),zero_div,mul_zero,
    zero_add,true_and]
  intros
  ring

end Virial.RandomMatching.Inverse.Noise
end

/-! Uniform bounds and row sums for the exact and ideal transition matrices. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r d : ℕ} (u : Stub n r → Fin d) {a : ℝ}

theorem extra_bounds (hr : 3 ≤ r) : 0 ≤ extra r ∧ extra r ≤ r := by
  have h : (3:ℝ) ≤ r := by exact_mod_cast hr
  unfold extra
  constructor <;> linarith

theorem table_rows (hr : 3 ≤ r) (i : Fin d) :
    ∑ j, table u i j = extra r * active u i := by
  simp_rw [table_value]
  rw [← sum_div,row_sum u hr]
  unfold active
  split
  · next h => simp [h]
  · next h => field_simp

theorem table_norm (hr : 3 ≤ r) (i j : Fin d) : |table u i j| ≤ r := by
  have hb := incidence_bounds u hr i j
  have hp : 0 ≤ pop u i := Nat.cast_nonneg _
  rw [table_value,abs_of_nonneg (div_nonneg hb.1 hp)]
  rcases hp.eq_or_lt with h|h
  · rw [← h,div_zero]; exact Nat.cast_nonneg _
  · rw [div_le_iff₀ h]
    exact hb.2.trans (mul_le_mul_of_nonneg_right (extra_bounds hr).2 hp)

theorem freq_norm (hn : 0 < n) (hr : 3 ≤ r) (i : Fin d) : |freq u i| ≤ 1 := by
  have h (j : Fin d) (_ : j ∈ univ) : 0 ≤ freq u j :=
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  rw [abs_of_nonneg (h _ (mem_univ _))]
  exact (single_le_sum h (mem_univ _)).trans_eq (freq_total u hn hr)

theorem ideal_norm (hn : 0 < n) (hr : 3 ≤ r) (ha : 0 ≤ a) (hu : a ≤ 1)
    (i j : Fin (d+1)) : |ideal u a i j| ≤ r := by
  obtain ⟨e,f,g,h⟩ := ideal_value hr u a
  have hx : |extra r| ≤ (r:ℝ) := by rw [abs_of_nonneg (extra_bounds hr).1]; exact (extra_bounds hr).2
  have hy : |1-a| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hu)]; linarith
  have hw (i : Fin d) : |active u i| ≤ 1 := by unfold active; split <;> simp
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [e,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx
    · rw [f,abs_mul,abs_mul,abs_of_nonneg ha]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        ((mul_le_of_le_one_right ha (freq_norm u hn hr j)).trans hu)).trans hx
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [g,abs_mul,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        ((mul_le_of_le_one_right (abs_nonneg _) hy).trans (hw i))).trans hx
    · rw [h,abs_mul,abs_of_nonneg ha]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (table_norm u hr i j)

theorem ideal_rows (hn : 0 < n) (hr : 3 ≤ r) (a : ℝ) (i : Fin (d+1)) :
    ∑ j, ideal u a i j = extra r * (if i = 0 then 1 else active (withDummy u) i) := by
  obtain ⟨e,f,g,h⟩ := ideal_value hr u a
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Fin.sum_univ_succ,e]
    simp only [f,← mul_sum,freq_total u hn hr,if_true]
    ring
  · rw [Fin.sum_univ_succ,g]
    simp only [h,← mul_sum,table_rows u hr,Fin.succ_ne_zero,if_false,active,pop_succ]
    ring

end Virial.RandomMatching.Inverse.Noise
end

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
  · field_simp; ring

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
end

/-! Represent a conditional pairing by matching left and right labels in the same finite type. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r d : ℕ} {u v : Stub n r → Fin d} {p : Pairing n r} {A : ℝ}

theorem marked_right (h : ∀ x, v (p x) = u x) (D : EdgeSet n r) (x : Stub n r) :
    markLabel v p.symm D (p x) = markLabel u (Equiv.refl _) D x := by
  simp [markLabel,zero_ne_next,h]

theorem mark_iff (D : EdgeSet n r) (x y : Stub n r) :
    markLabel u (Equiv.refl _) D x = markLabel u (Equiv.refl _) D y ↔
      pooled u D x = pooled u D y := by
  by_cases hx : x ∈ D <;> by_cases hy : y ∈ D <;> simp [pooled,markLabel,zero_ne_next,hx,hy]

theorem pooled_large (D : EdgeSet n r) (h : large (markLabel u (Equiv.refl _) D) A) :
    large (pooled u D) A := by
  intro x
  simpa only [mark_iff] using h x

theorem marked_flat (h : ∀ x, v (p x) = u x) (D : EdgeSet n r) :
    ∃ w : ℝ, ∀ q, (scatter (pooled u D) p).mass q =
      if ∀ x, markLabel v p.symm D (q x) = markLabel u (Equiv.refl _) D x then w else 0 := by
  refine ⟨((fiber (pooled u D) p).card:ℝ)⁻¹,fun q => ?_⟩
  have he : q ∈ fiber (pooled u D) p ↔
      ∀ x, markLabel v p.symm D (q x) = markLabel u (Equiv.refl _) D x := by
    rw [mem_fiber]
    have hh (y) : markLabel v p.symm D y = markLabel u (Equiv.refl _) D (p.symm y) := by
      simpa only [p.apply_symm_apply] using marked_right h D (p.symm y)
    simp only [hh,mark_iff]
    constructor
    · intro H x
      simpa using (H (q x)).symm
    · intro H y
      simpa using (H (q.symm y)).symm
  simp only [scatter,uniform,he]

theorem dummy_flat {P : Law (Pairing n r)} {N : ℕ} (h : Uniform P u v N)
    (hg : 2*(n:ℝ) ≤ A*N) :
    large (withDummy v) A ∧ ∃ w : ℝ, ∀ q, P.mass q =
      if ∀ x, withDummy v (q x) = withDummy u x then w else 0 := by
  constructor
  · intro y
    change 2*(n:ℝ) ≤ A * pop (withDummy v) (v y).succ
    rw [pop_succ,pop,h.card]
    exact hg
  · simpa only [withDummy,Fin.succ_inj] using h.flat

end Virial.RandomMatching.Inverse.Noise
end

/-! An entrywise error of order z/n stays summable across the chosen logarithmic window. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {r n d m k : ℕ} {A U z a : ℝ} {u v : Stub n r → Fin d}
  {D : EdgeSet n r} {p : Pairing n r}

def amplification (d r : ℕ) (A : ℝ) :=
  ((d:ℝ)+1) * (2*((d:ℝ)+1)*r*Stable.loss d r A)

theorem amp_nonneg (d r : ℕ) (ha : 0 ≤ A) : 0 ≤ amplification d r A := by
  unfold amplification Stable.loss Stable.coeff
  positivity

theorem trace_error (b : Budget n r m A U) (hd : ((d:ℝ)+1)*r ≤ A)
    (l : Stable u (Equiv.refl _) D a A z) (h : Stable v p.symm D a A z)
    (hk : k ≤ m) :
    |((table (markLabel v p.symm D) * table (markLabel u (Equiv.refl _) D))^k).trace -
      ((ideal v a * ideal u a)^k).trace| ≤ amplification d r A * U^2 * z/n := by
  have ha := l.big.le
  have hu := b.pos
  have hz := zero_le_one.trans l.unit
  have hr : 1 ≤ (r:ℝ) := Nat.one_le_cast.mpr (by have := h.deg; omega)
  have he : 0 ≤ Stable.loss d r A := by unfold Stable.loss Stable.coeff; positivity
  have ht := h.close.trace_pair l.close hr (by positivity) (by simp) k
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at ht
  have hb : ((d:ℝ)+1)*r ≤ base r A := by
    have hw : 1 ≤ (2:ℝ)^r := one_le_pow₀ (by norm_num)
    have hh := le_mul_of_one_le_left ha (one_le_mul_of_one_le_of_one_le hw hw)
    unfold base
    linarith
  have hp : ((((d:ℝ)+1)*r)^2)^k ≤ U := by
    rw [← pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hb _).trans
      ((pow_le_pow_right₀ (one_base r ha) (by omega : 2*k ≤ 4*m)).trans b.grow)
  have hl := b.size_le k (by omega)
  refine ht.trans ?_
  calc
    _ ≤ ((d:ℝ)+1) * (U * U * (2*((d:ℝ)+1)*r*(Stable.loss d r A * z / n))) := by
        gcongr
    _ = _ := by unfold amplification; ring

def allowance (d r : ℕ) (A : ℝ) (n : ℕ) := (6 + amplification d r A)/root8 n

theorem allowance_zero (d r : ℕ) (A : ℝ) : Tendsto (allowance d r A) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop root_top

theorem sum_cost (b : Budget n r m A U) (ha : 0 ≤ A) (hg : U^7 ≤ root8 n) :
    2*U^7/n + (m:ℝ)*(2*U^6/n + 2*U^6/n + amplification d r A * U^2 * tolerance n/n)
      ≤ allowance d r A n := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr b.hn
  have hu := b.pos
  have ho := (one_le_pow₀ b.one (n := 7)).trans hg
  have hx := zero_lt_one.trans_le ho
  have hm := b.size_le m (by omega)
  have ht := amp_nonneg d r ha
  have hz : 0 ≤ tolerance n := by unfold tolerance; positivity
  have hy := (pow_le_pow_right₀ b.one (by decide : 3 ≤ 7)).trans hg
  calc
    _ ≤ 2*U^7/n + U*(2*U^6/n + 2*U^6/n + amplification d r A * U^2 * tolerance n/n) := by gcongr
    _ = (6*U^7 + amplification d r A * U^3 * tolerance n)/n := by ring
    _ ≤ (6*root8 n + amplification d r A * root8 n * tolerance n)/n := by gcongr
    _ ≤ (6*root8 n*tolerance n + amplification d r A * root8 n * tolerance n)/n := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ ho)
    _ = _ := by
      rw [allowance,tolerance,← root_eight n]
      field_simp
      <;> ring

end Virial.RandomMatching.Inverse.Noise
end

/-! The leading trace term has the same interpolation at every positive even length, including the parallel-pair coordinate. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Bass
variable {r : ℕ} {a : ℝ}

theorem target_rate (F : Base r) (hd : 3 ≤ r) (ha : 0 ≤ a) (hu : a ≤ 1) (i : ℕ) :
    ((2*(i+1):ℕ):ℝ) * (target F hd ha hu).rate i =
      (1-a^(2*(i+1))) * (extra r)^(2*(i+1)) +
      a^(2*(i+1))*(((2*(i+1):ℕ):ℝ)*(model hd F).rate i) := by
  simp only [target,withPairs,Base.profile,graph_rates,model_formula]
  by_cases hi : i = 0
  · subst i
    norm_num [pairRate,extra]
    <;> ring
  · simp only [if_neg hi,Spectrum.baseline,extra,pow_mul]
    push_cast
    have hx : 0 < (i:ℝ)+1 := by positivity
    field_simp
    <;> ring

theorem compare_rate {p q x y t u w b e f : ℝ}
    (hw : 1 ≤ w) (ha : 0 ≤ a) (hu : a ≤ 1)
    (hp : w*p = b+a*(w*q)) (hx : |x-w*t| ≤ e) (hy : |y-w*u| ≤ e)
    (hz : |x-(b+a*y)| ≤ f) :
    |p-t| ≤ |q-u|+(e+e+f) := by
  have h₁ : |a*(y-w*u)| ≤ e := by
    rw [abs_mul,abs_of_nonneg ha]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hy
  have h₂ : |a*(w*(q-u))| ≤ w*|q-u| := by
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (zero_le_one.trans hw)]
    exact mul_le_of_le_one_left (mul_nonneg (zero_le_one.trans hw) (abs_nonneg _)) hu
  have he := (abs_nonneg _).trans hx
  have hf := (abs_nonneg _).trans hz
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans hw)
  rw [show w * |p-t| = |w * (p-t)| by rw [abs_mul,abs_of_nonneg (zero_le_one.trans hw)]]
  have hg := le_mul_of_one_le_left (show 0 ≤ e+e+f by positivity) hw
  rw [abs_le] at h₁ h₂ hx hz ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hx.1,hx.2,hz.1,hz.2,hg,hp]

end Virial.RandomMatching.Inverse.Noise
end

/-! The drift of the conditional Poisson means on one accurate exposure, including the coordinate for parallel pairs. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Bass
variable {r n m d N : ℕ} {A U a : ℝ} {u v : Stub n r → Fin d}
  {P : Law (Pairing n r)} {D : EdgeSet n r} {p : Pairing n r} {F : Base r}

theorem reliable_of_stable (hd : 3 ≤ r) (ha : 0 ≤ a) (hu : a ≤ 1)
    (b : Budget n r m A U) (hg : U^7 ≤ root8 n) (ht : ((d:ℝ)+1)*r ≤ A)
    (law : Uniform P u v N) (hp : P.mass p ≠ 0)
    (hs : 2*(n:ℝ) ≤ A*N) (hc : (Fintype.card F.graph.Dart:ℝ) ≤ A) (tr : Traced F u v N)
    (left : Stable u (Equiv.refl _) D a A (tolerance n))
    (right : Stable v p.symm D a A (tolerance n)) :
    reliable u p A (target F hd ha hu) m (allowance d r A n) D := by
  have hA := left.big.le
  have h := law.support hp
  have bal := pop_balance h
  have marked := pop_balance (marked_right h D)
  obtain ⟨hv,w,hw⟩ := dummy_flat law hs
  obtain ⟨q,hq⟩ := marked_flat h D
  let Q := scatter (pooled u D) p
  let cost := 2*U^6/n + 2*U^6/n + amplification d r A * U^2 * tolerance n/n
  have he (i : Fin m) : |(target F hd ha hu).rate i - mean Q i| ≤
      |(model hd F).rate i - mean P i| + cost := by
    have hx := mean_trace b hd hA hq right.classes marked i
    have hy := mean_trace b hd hA hw hv (dummy_balance bal) i
    have hz := trace_error b ht left right (show i.val+1 ≤ m by omega)
    rw [trace_ideal b.hn hd bal a _ (by omega)] at hz
    exact compare_rate (Nat.one_le_cast.mpr (by omega : 1 ≤ 2*(i.val+1)))
      (pow_nonneg ha _) (pow_le_one₀ ha hu) (target_rate F hd ha hu i) hx hy hz
  refine ⟨pooled_large _ left.classes,?_⟩
  have hh := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh.trans ((add_le_add (fit_drift hd b law hA hs hc tr) le_rfl).trans (sum_cost b hA hg))

theorem supported_mono {X : Type} [Fintype X] {S T : Set X} (P : Law X)
    (h : ∀ x, P.mass x ≠ 0 → x ∈ S → x ∈ T) : eventMass P S ≤ eventMass P T := by
  rw [eventMass,eventMass,tsum_fintype,tsum_fintype]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : P.mass x = 0
  · simp [Set.indicator,hx]
  by_cases hs : x ∈ S
  · rw [Set.indicator_of_mem hs,Set.indicator_of_mem (h x hx hs)]
  rw [Set.indicator_of_notMem hs]
  by_cases ht : x ∈ T <;> simp [Set.indicator,ht,P.nonneg]

theorem masks_bound (hd : 3 ≤ r) (ha : 0 ≤ a) (hu : a ≤ 1)
    (hn : 4 ≤ n) (b : Budget n r m A U) (hg : U^7 ≤ root8 n) (ht : ((d:ℝ)+1)*r ≤ A)
    (law : Uniform P u v N) (hp : P.mass p ≠ 0)
    (hs : 2*(n:ℝ) ≤ A*N) (hc : (Fintype.card F.graph.Dart:ℝ) ≤ A) (tr : Traced F u v N)
    (lu : separated u) (lv : separated v)
    (left : Margin u a A (tolerance n)) (right : Margin v a A (tolerance n)) :
    eventMass (marks n r ha) {S | ¬reliable u p A (target F hd ha hu) m (allowance d r A n) S}
      ≤ omission d n := by
  have hz := zero_lt_one.trans_le left.unit
  have hx := accuracy ha hu hd hn hz lu (Equiv.refl _)
  have hy := accuracy ha hu hd hn hz lv p.symm
  rw [omission,two_mul]
  refine le_trans ?_ (add_le_add hx hy)
  refine (supported_mono _ ?_).trans (error_union _ (Set.Subset.refl _))
  intro S hS hbad
  by_contra he
  have h₁ : Accurate u (Equiv.refl _) S a (tolerance n) :=
    Classical.byContradiction fun H => he (Or.inl H)
  have h₂ : Accurate v p.symm S a (tolerance n) :=
    Classical.byContradiction fun H => he (Or.inr H)
  have hs' : S.card = removed n r a := deletion_size hS
  exact hbad (reliable_of_stable hd ha hu b hg ht law hp hs hc tr
    ⟨h₁,left,hs'⟩ ⟨h₂,right,hs'⟩)

end Virial.RandomMatching.Inverse.Noise
end

/-! Unconditional Poisson approximation for the canonical noisy lift with fixed retention strictly between zero and one. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Bass
variable {r n d N : ℕ} {a A : ℝ} {F : Base r} {l : Filter ℕ}

theorem margins {P : Law (Pairing n r)} {u v : Stub n r → Fin d}
    (hd : 3 ≤ r) (ha : 0 ≤ a) (hu : a ≤ 1) (hA : 0 < A) (hn : 0 < n)
    (hz : 1 ≤ tolerance n) (ht : A*tolerance n ≤ n) (hp : 4 ≤ A*(1-a))
    (hm : 4*(n:ℝ) ≤ A*(a*N)) (law : Uniform P u v N) :
    Margin u a A (tolerance n) ∧ Margin v a A (tolerance n) := by
  have hv (i : Fin d) (hi : 0 < pop v i) : 4*(n:ℝ) ≤ A*(a*pop v i) := by
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.cast_pos.mp hi)
    rw [← (mem_filter.mp hy).2,pop,law.card]
    exact hm
  obtain ⟨p,h⟩ := atom P
  have he := pop_balance (law.support h.ne')
  refine ⟨⟨ha,hu,hA,hn,hd,hz,ht,hp,?_⟩,⟨ha,hu,hA,hn,hd,hz,ht,hp,hv⟩⟩
  intro i
  rw [he]
  exact hv i

def typesCount (F : Base r) := Fintype.card (Fin F.order × Fin F.order)

theorem scale_exists (F : Base r) (ha : 0 < a) (hu : a < 1) :
    ∃ A : ℝ, 0 < A ∧ 4 ≤ A*(1-a) ∧ 2*F.order ≤ A*a ∧
      (Fintype.card F.graph.Dart:ℝ) ≤ A ∧ ((typesCount F:ℝ)+1)*r ≤ A := by
  let b := (4:ℝ)/(1-a)
  let c := 2*(F.order:ℝ)/a
  let d := (Fintype.card F.graph.Dart:ℝ)
  let e := ((typesCount F:ℝ)+1)*r
  let A := 1+b+c+d+e
  have ht := sub_pos.mpr hu
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have he : 0 ≤ e := by unfold e; positivity
  refine ⟨A,by unfold A; positivity,(div_le_iff₀ ht).mp ?_,(div_le_iff₀ ha).mp ?_,?_,?_⟩
  · change b ≤ A
    unfold A; linarith
  · change c ≤ A
    unfold A; linarith
  · change d ≤ A
    unfold A; linarith
  · change e ≤ A
    unfold A; linarith

theorem interior_means (hd : 3 ≤ r) (hl : l ≤ atTop) (ha : 0 < a) (hu : a < 1)
    (hF : ∀ᶠ n in l, admissible F n) :
    MeanControl F hd ha.le hu.le l := by
  haveI : NeZero r := ⟨by omega⟩
  obtain ⟨A,hA,hp,hN,hc,hdim⟩ := scale_exists F ha hu
  let d := typesCount F
  refine ⟨A,width r A,hA.le,width_pos r hA.le,allowance d r A,omission d,
    (allowance_zero _ _ _).mono_left hl,(omission_zero _).mono_left hl,?_⟩
  have he : ∀ᶠ n : ℕ in l, envelope r A ^ 168 ≤ (n:ℝ) :=
    (cast_top.mono_left hl).eventually (eventually_ge_atTop _)
  filter_upwards [hF,he,(eventually_ge_atTop 4).filter_mono hl] with n hn hsize hn'
  let C := chartAt F hd hn
  let N := hn.choose
  have ht : 2*(n:ℝ) = F.order*(N:ℝ) := by exact_mod_cast hn.choose_spec
  have hm : 4*(n:ℝ) ≤ A*(a*N) := by
    linarith only [ht,mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg N)]
  have hs : 2*(n:ℝ) ≤ A*N := by
    have hx := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (Nat.cast_nonneg N) hu.le) hA.le
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [canonical,dif_pos hn]
  have hq := amp_nonneg d r hA.le
  have hr : 0 ≤ root8 n := Real.sqrt_nonneg _
  refine ⟨d,N,C.source,C.target,C.uniform,by unfold allowance; positivity,?_⟩
  intro m _ hw p hmass
  obtain ⟨b,hg,hz,hz'⟩ := window hA.le rfl hsize hw
  obtain ⟨h₁,h₂⟩ := margins hd ha.le hu.le hA (by omega) hz' hz hp hm C.uniform
  apply masks_bound hd ha.le hu.le hn' b hg hdim C.uniform hmass hs hc
    (fun i => ⟨C.ports.census C.uniform _⟩) _ _ h₁ h₂
  · intro x y he ht'
    exact C.source_inj ht' (by rw [he])
  · intro x y he ht'
    exact C.target_inj ht' (by rw [he])

theorem forward_interior (hd : 3 ≤ r) (hl : l ≤ atTop) (ha : 0 < a) (hu : a < 1)
    (hF : ∀ᶠ n in l, admissible F n) :
    Forward F hd ha.le hu.le l :=
  forward_of_means hd hl ha.le hu.le (interior_means hd hl ha hu hF)

end Virial.RandomMatching.Inverse.Noise
end

/-! One-count testing for two fixed bases. Exact-size deletion is followed by uniform rematching of the exposed stubs and a single conditioning on simplicity. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Bass
variable {r : ℕ} {a : ℝ} {F G : Base r} {l : Filter ℕ}

/-- For fixed nominal retention a, some positive logarithmic window works
for every growing order in that window. Equality is on the consistent side.
The event being observed and the experiment are both concrete. -/
theorem threshold [l.NeBot] (hd : 3 ≤ r) (hl : l ≤ atTop)
    (ha : 0 ≤ a) (hu : a ≤ 1) (hne : F.characteristic ≠ G.characteristic)
    (hF : ∀ᶠ n in l, admissible F n) (hG : ∀ᶠ n in l, admissible G n) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ → ℕ, Tendsto k l atTop → logRange l k c →
      (tests (experiment F hd ha) (experiment G hd ha) k l ↔
        ∃ z ∈ Profile.changed (F.profile hd ha hu) (G.profile hd ha hu),
          Real.sqrt ((r:ℝ)-1) ≤ a * Real.sqrt ‖z‖) := by
  rcases ha.eq_or_lt with he|h₀
  · subst a
    exact ⟨1,zero_lt_one,fun k _ _ => threshold_zero F G hd k⟩
  rcases hu.eq_or_lt with he|h₁
  · subst a
    exact threshold_one hd hl hne hF hG
  exact threshold_of_forward hd hl ha hu hne hF hG (forward_interior hd hl h₀ h₁ hF)
    (forward_interior hd hl h₀ h₁ hG)

end Virial.RandomMatching.Inverse.Noise
end
