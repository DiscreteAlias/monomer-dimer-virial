import Virial.RandomNoiseStationary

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
    field_simp <;> simp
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
      field_simp <;> simp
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
