import Virial.RandomConnectedCubicTable

/-!
# Uniform fibres over a concrete incidence bijection
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

variable {n : ℕ} {u : Stub n 3 → E} {G : Layout} {s : Bool}

/-- Each vertex has its own three incident base labels in port order.
The base vertices all have the same number of copies. -/
structure Fibres (u : Stub n 3 → E) (G : Layout) (s : Bool) : Prop where
  uniform : ∀ i, Noise.pop u i = (n:ℝ)/22
  atRow : ∀ v, ∃ k, ∀ b, u (v,b) = G s (k,b)

theorem Fibres.separated (hf : Fibres u G s) : Noise.separated u := by
  rintro ⟨v,b⟩ ⟨v',c⟩ hv he
  change v = v' at hv
  subst v'
  obtain ⟨k,h⟩ := hf.atRow v
  rw [h,h] at he
  rw [show b = c from congrArg Prod.snd ((G s).injective he)]

theorem Fibres.local_row (hf : Fibres u G s) (x : Stub n 3) (f : E → ℝ) :
    (∑ b, f (u (exit3 x b))) = branch G s f (u x) := by
  obtain ⟨v,i⟩ := x
  obtain ⟨k,h⟩ := hf.atRow v
  have ht : ∀ (i : F), ∀ a : F → ℝ,
      a (pivot i true) + a (pivot i false) = (∑ b, a b) - a i := by
    intro i a
    rw [Fin.sum_univ_three]
    have hs : (pivot i true = 1 ∧ pivot i false = 2 ∧ i = 0) ∨
        (pivot i true = 2 ∧ pivot i false = 0 ∧ i = 1) ∨
        (pivot i true = 0 ∧ pivot i false = 1 ∧ i = 2) :=
      (by decide : ∀ i : F, (pivot i true = 1 ∧ pivot i false = 2 ∧ i = 0) ∨
        (pivot i true = 2 ∧ pivot i false = 0 ∧ i = 1) ∨
        (pivot i true = 0 ∧ pivot i false = 1 ∧ i = 2)) i
    rcases hs with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;> rw [h₁,h₂,h₃] <;> ring
  simp only [Fintype.sum_bool,exit3,h,branch,liftRow,Equiv.symm_apply_apply,gather]
  exact ht i (fun b => f (G s (k,b)))

theorem Fibres.table (hf : Fibres u G s) (hn : 0 < n) (i j : E) :
    Noise.table u i j = branch G s (fun k => if k = j then 1 else 0) i := by
  let f := fun k : E => if k = j then (1:ℝ) else 0
  let b := branch G s f i
  have he : Noise.incidence u i j = (Noise.pop u i) * b := by
    rw [turn_sum,Noise.pop]
    trans ∑ x : Stub n 3, if u x = i then b else 0
    · refine sum_congr rfl fun x _ => ?_
      by_cases hi : u x = i
      · simp only [hi,true_and,if_true]
        exact (hf.local_row x f).trans (by rw [hi])
      simp [hi]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hp : Noise.pop u i ≠ 0 := by rw [hf.uniform]; positivity
  rw [Noise.table_value,he,mul_comm,mul_div_cancel_right₀ _ hp]

theorem Fibres.ideal (hf : Fibres u G s) (hn : 0 < n) (i j : Label) :
    Noise.ideal u retention i j / 2 = idealStep G s (atom j) i := by
  have hz (i : E) : Noise.active u i = 1 := by
    have hp : Noise.pop u i ≠ 0 := by rw [hf.uniform]; positivity
    simp [Noise.active,hp]
  have hfq (i : E) : Noise.freq u i = 1/66 := by
    have hp : (n:ℝ) ≠ 0 := by positivity
    rw [Noise.freq,hf.uniform]
    push_cast
    field_simp
    ring
  have hex : Noise.extra 3 = 2 := by norm_num [Noise.extra]
  obtain ⟨h0,hl,hr,ht⟩ := Noise.ideal_value (by decide : 3 ≤ 3) u retention
  refine Fin.cases ?_ (fun e => ?_) i
  · rw [(ideal_rows G s (atom j)).1,← pi0]
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [h0,hex,pi_values.1]; ring
    rw [hl,hfq,hex,pi_values.2]; ring
  rw [(ideal_rows G s (atom j)).2]
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [hr,hz,hex]
    simp [atom,branch,liftRow,gather]
  rw [ht,hf.table hn]
  simp only [atom,Fin.succ_inj,Ne.symm (Fin.succ_ne_zero k),if_false,mul_zero,add_zero]
  ring

end Window
end Virial.RandomMatching.Connected
