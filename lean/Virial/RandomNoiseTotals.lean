import Virial.RandomNoiseCovariance
import Virial.RandomNoiseRoot
import Virial.RandomNoiseCenter
import Virial.RandomNoisePerturb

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
