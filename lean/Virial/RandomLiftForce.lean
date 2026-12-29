import Virial.RandomSingleLift
import Virial.RandomCircuitPatterns
import Virial.RandomFlowIntegral

/-!
# Conditioning within base-edge types

The conditioning transformation works on a product of independent uniform
bijections. Prescriptions inconsistent with the types have probability zero.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation Stein Forcing

variable {n r : ℕ}

def expectation {X : Type} [Fintype X] (P : Law X) (f : X → ℝ) : ℝ :=
  ∑ x, P.mass x * f x

theorem total {X : Type} [Fintype X] (P : Law X) : ∑ x, P.mass x = 1 := by
  have ht := P.total.tsum_eq
  rw [tsum_fintype] at ht
  exact ht

def types {K : Type} [DecidableEq K] (u v : Stub n r → K) : Finset (Pairing n r) :=
  univ.filter fun p => ∀ x, v (p x) = u x

variable {K : Type} [DecidableEq K] {u v : Stub n r → K}

theorem typed {p : Pairing n r} : p ∈ types u v ↔ ∀ x, v (p x) = u x := by simp [types]

theorem force_typed {s : Prescription n r} {w : Pairing n r} (hw : w ∈ types u v)
    (hf : Fits s w) {p : Pairing n r} (hp : p ∈ types u v) :
    force s p ∈ types u v := by
  induction s with
  | nil => exact hp
  | cons e s ih =>
    have hh := typed.mp (ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)))
    have ht : v e.2 = u e.1 := by rw [← hf e (List.mem_cons_self ..),typed.mp hw]
    let t := force s p
    have hty : u (t.symm e.2) = u e.1 := by
      rw [← hh]; change v (t (t.symm e.2)) = _; rw [t.apply_symm_apply,ht]
    apply typed.mpr
    intro x
    change v (t (Equiv.swap e.1 (t.symm e.2) x)) = _
    refine (hh _).trans ?_
    by_cases h : x = e.1
    · rw [h,Equiv.swap_apply_left,hty]
    by_cases h' : x = t.symm e.2
    · rw [h',Equiv.swap_apply_right,hty]
    rw [Equiv.swap_apply_of_ne_of_ne h h']

theorem fiber {s : Prescription n r} {a b : Pairing n r}
    (ha : a ∈ types u v) (hb : b ∈ types u v) (hfa : Fits s a) (hfb : Fits s b) :
    ((types u v).filter (fun p => force s p = a)).card =
      ((types u v).filter (fun p => force s p = b)).card := by
  let σ := a.symm.trans b
  have hσ (e) (he : e ∈ s) : σ e.2 = e.2 := by
    change b (a.symm e.2) = e.2
    rw [show a.symm e.2 = e.1 from a.symm_apply_eq.mpr (hfa e he).symm, hfb e he]
  have hv (x) : v (σ x) = v x := by
    change v (b (a.symm x)) = v x
    rw [typed.mp hb, ← typed.mp ha (a.symm x), a.apply_symm_apply]
  let E : Equiv.Perm (Pairing n r) :=
    ⟨fun p => p.trans σ, fun p => p.trans σ.symm,
      by intro p; apply Equiv.ext; intro x; simp, by intro p; apply Equiv.ext; intro x; simp⟩
  have hab : E a = b := by
    apply Equiv.ext
    intro x
    change b (a.symm (a x)) = b x
    rw [a.symm_apply_apply]
  have he (p : Pairing n r) : E p ∈ types u v ↔ p ∈ types u v := by
    simp only [typed, show ∀ x, E p x = σ (p x) from fun _ => rfl,hv]
  have hf (p : Pairing n r) : force s (E p) = b ↔ force s p = a := by
    rw [show force s (E p) = E (force s p) from force_relabel _ _ _ hσ, ← hab]
    exact E.injective.eq_iff
  refine card_bij (fun p _ => E p) ?_ ?_ ?_
  · intro p hp
    rw [mem_filter,he,hf]
    exact mem_filter.mp hp
  · exact fun _ _ _ _ h => E.injective h
  · intro q hq
    obtain ⟨p,rfl⟩ := E.surjective q
    rw [mem_filter,he,hf] at hq
    exact ⟨p,mem_filter.mpr hq,rfl⟩

theorem force_sum {s : Prescription n r} {a : Pairing n r}
    (ha : a ∈ types u v) (hf : Fits s a) (f : Pairing n r → ℝ) :
    (∑ p ∈ types u v, f (force s p)) =
      (((types u v).filter fun p => force s p = a).card:ℝ) *
      ∑ p ∈ (types u v).filter (Fits s), f p := by
  have h (p) (hp : p ∈ types u v) : f (force s p) =
      ∑ w ∈ (types u v).filter (Fits s), if force s p = w then f w else 0 := by
    have hh := mem_filter.mpr ⟨force_typed ha hf hp,force_fits s (consistent_of_fits hf) p⟩
    rw [sum_eq_single_of_mem _ hh]
    · simp
    · intro w _ hne
      exact if_neg (Ne.symm hne)
  rw [sum_congr rfl h, sum_comm,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, fiber (mem_filter.mp hw).1 ha (mem_filter.mp hw).2 hf]


variable {A : ℝ} {P : Law (Pairing n r)}

theorem expectation_types {w : ℝ} (h : ∀ p, P.mass p = if ∀ x, v (p x) = u x then w else 0)
    (f : Pairing n r → ℝ) : expectation P f = w * ∑ p ∈ types u v, f p := by
  simp only [expectation,h, types,sum_filter,mul_sum,ite_mul,zero_mul,mul_ite,mul_zero]

def prob (P : Law (Pairing n r)) (s : Prescription n r) :=
  expectation P (fun p => if Fits s p then 1 else 0)

theorem force_condition (hP : Blocks P A) (s : Prescription n r) (f : Pairing n r → ℝ) :
    expectation P (fun p => if Fits s p then f p else 0) =
      prob P s * expectation P (fun p => f (force s p)) := by
  obtain ⟨D,u,v,w,_,he⟩ := hP
  have et := expectation_types (P := P) (u := u) (v := v) (w := w) he
  rw [prob, et, et, et,
    ← sum_filter,← sum_filter]
  by_cases h : ((types u v).filter (Fits s)).Nonempty
  · obtain ⟨a,ha⟩ := h
    obtain ⟨hat,haf⟩ := mem_filter.mp ha
    have h₁ := force_sum hat haf (fun _ => 1)
    have h₂ : w * (∑ _p ∈ types u v, (1:ℝ)) = 1 := by
      rw [← et (fun _ => 1)]
      simp [expectation,total]
    rw [h₁] at h₂
    rw [force_sum hat haf f]
    linear_combination -(w * (∑ p ∈ (types u v).filter (Fits s), f p)) * h₂
  · rw [not_nonempty_iff_eq_empty.mp h,sum_empty,sum_empty,mul_zero,zero_mul]

theorem nonneg (P : Law (Pairing n r)) (s : Prescription n r) : 0 ≤ prob P s := by
  exact sum_nonneg (fun p _ => mul_nonneg (P.nonneg p) (by dsimp only; split <;> norm_num))

end Virial.RandomMatching.Inverse.Lift
