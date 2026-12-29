import Virial.RandomNoisePoolMatrix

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
  ring_nf <;> simp

end Virial.RandomMatching.Inverse.Noise
