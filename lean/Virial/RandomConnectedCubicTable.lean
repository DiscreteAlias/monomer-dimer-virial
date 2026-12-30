import Virial.RandomConnectedPoolAction

/-!
# Identify a route turn with one half of the ordered slot incidence table
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

variable {n : ℕ}

def choice3 (p : Fin 3 × Bool) : Noise.Slots 3 :=
  ⟨(p.1,pivot p.1 p.2), (by decide : ∀ (i : Fin 3) (b : Bool), i ≠ pivot i b) _ _⟩

theorem choice_bijective : Function.Bijective choice3 := by
  constructor
  · exact (by decide : ∀ a b, choice3 a = choice3 b → a = b)
  · rintro ⟨⟨i,j⟩,h⟩
    obtain ⟨c,hc⟩ := (by decide : ∀ i j : Fin 3, i ≠ j → ∃ c, pivot i c = j) i j h
    exact ⟨(i,c),Subtype.ext (Prod.ext rfl hc)⟩

def exit3 (x : Stub n 3) (b : Bool) : Stub n 3 := (x.1,pivot x.2 b)

theorem turn_sum {d : ℕ} (u : Stub n 3 → Fin d) (i j : Fin d) :
    Noise.incidence u i j =
      ∑ x : Stub n 3, ∑ b : Bool,
        if u x = i ∧ u (exit3 x b) = j then (1:ℝ) else 0 := by
  rw [Noise.incidence_sum,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [← (Equiv.ofBijective choice3 choice_bijective).sum_comp,Fintype.sum_prod_type]
  rfl

def rowPay (u : Stub n 3 → Label) (i j : Label) (x : Stub n 3) :=
  (if u x = i then (Noise.pop u i)⁻¹ else 0) *
    ((atom j (u (exit3 x false)) + atom j (u (exit3 x true)))/2)

theorem pay_sum (u : Stub n 3 → Label) (i j : Label) :
    ∑ x, rowPay u i j x = Noise.table u i j / 2 := by
  rw [Noise.table_value,turn_sum,sum_div,sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool]
  by_cases hi : u x = i <;> simp [rowPay,atom,hi,div_eq_mul_inv]
  <;> ring

theorem port_table (B : Mask n 67) (x : Port n) (j : Label) :
    table B x j = Noise.table (if x.1 then B.left else B.right) (shade B x) j / 2 := by
  rw [table,average,← pay_sum,Fintype.sum_prod_type,Fintype.sum_bool]
  have hl (x : Stub n 3) : ((row B (sector B (false,x))).card:ℝ) =
      Noise.pop B.right (B.left x) := pool_left B x
  have hr (x : Stub n 3) : ((row B (sector B (true,x))).card:ℝ) =
      Noise.pop B.left (B.right x) := (pool_right B x).trans (Noise.pop_balance B.typed _).symm
  rcases x with ⟨_|_,x⟩
  · simp only [hl]
    simp [row,sector,shade,turn,exit3,rowPay]
  simp only [hr]
  simp [row,sector,shade,turn,exit3,rowPay]

end Window
end Virial.RandomMatching.Connected
