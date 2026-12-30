import Virial.RandomConnectedPhysical

/-!
# The probability that one script meets a forbidden vertex

The set of excluded vertices grows after every step. The same set is
passed to the second arm so that contacts between arms also count.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

variable {n d u v K : ℕ} {B : Mask n d} {H C : ℝ}
abbrev Rows (n : ℕ) := Finset (Bool × Fin n)

def avoids : Rows n → Arm n → Prop
  | _, [] => True
  | U, (z,_)::a => vertex z ∉ U ∧ avoids (insert (vertex z) U) a

def test (f : Rows n → ℝ) : Rows n → Arm n → ℝ
  | U, [] => f U
  | U, (z,_)::a =>
    if vertex z ∈ U then 1 else test f (insert (vertex z) U) a

theorem test_append (f : Rows n → ℝ) (U : Rows n) (a b : Arm n) :
    test f U (a ++ b) = test (fun V => test f V b) U a := by
  induction a generalizing U with
  | nil => rfl
  | cons i a ih =>
    obtain ⟨z,c⟩ := i
    simp [test,ih]

theorem test_zero (U : Rows n) (a : Arm n) :
    test (fun _ => 0) U a = if avoids U a then 0 else 1 := by
  induction a generalizing U with
  | nil => simp [test,avoids]
  | cons i a ih =>
    obtain ⟨z,c⟩ := i
    by_cases hz : vertex z ∈ U <;> simp [test,avoids,ih,hz]

theorem row_hit (hH : 0 ≤ H) (hm : ∀ x z, (draw B x).mass z ≤ H)
    (U : Rows n) (hk : U.card ≤ K) (x : Port n) :
    expectation (draw B x) (fun z => if vertex z ∈ U then 1 else 0) ≤ 3*K*H := by
  let s := univ.filter fun z : Port n => vertex z ∈ U
  have hc : s.card ≤ K*3 := by
    let f := fun z : Port n => (vertex z,z.2.2)
    have hi : Function.Injective f := by
      rintro ⟨r,i,c⟩ ⟨t,j,b⟩ h
      simpa [f,vertex,and_assoc] using h
    have he : s.card ≤ (U ×ˢ (univ : Finset (Fin 3))).card :=
      card_le_card_of_injOn f (fun z hz => mem_product.mpr ⟨(mem_filter.mp hz).2,mem_univ _⟩)
        hi.injOn
    rw [card_product,card_univ,Fintype.card_fin] at he
    exact he.trans (Nat.mul_le_mul_right 3 hk)
  simp only [expectation,mul_ite,mul_one,mul_zero,← sum_filter]
  refine (sum_le_sum (s := s) (fun z _ => hm x z)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hH
  rw [mul_comm]
  exact_mod_cast hc

def planAvg (B : Mask n d) (x : Port n) (u : ℕ) (f : Arm n → ℝ) :=
  ∑ a ∈ plans (Port n) u, wt turn (draw B) x a * f a

theorem plan_constant (B : Mask n d) (x : Port n) (u : ℕ) (c : ℝ) :
    planAvg B x u (fun _ => c) = c := read_const turn (draw B) x u c

theorem plan_step (B : Mask n d) (x : Port n) (u : ℕ) (f : Arm n → ℝ) :
    planAvg B x (u+1) f =
      expectation (draw B x) fun z =>
        (planAvg B (turn z false) u (fun a => f ((z,false)::a)) +
         planAvg B (turn z true) u (fun a => f ((z,true)::a))) / 2 := by
  unfold planAvg
  rw [expand,expectation]
  refine sum_congr rfl fun z _ => ?_
  simp only [Fintype.sum_bool,wt,mul_assoc,← mul_sum]
  ring
theorem test_bound {J : ℕ} (hH : 0 ≤ H) (hm : ∀ x z, (draw B x).mass z ≤ H)
    (hC : 0 ≤ C) (f : Rows n → ℝ) (hf : ∀ V, V.card ≤ J → f V ≤ C)
    (U : Rows n) (x : Port n) (u : ℕ) (hk : U.card+u ≤ J) (hj : J ≤ K) :
    planAvg B x u (test f U) ≤ u*(3*K*H)+C := by
  induction u generalizing U x with
  | zero =>
    simpa [planAvg,plans,wt,test] using hf U (by omega)
  | succ u ih =>
    rw [plan_step]
    let R := u*(3*K*H)+C
    refine le_trans (b := expectation (draw B x) (fun _ => R) + 0 + (3*K*H)*1)
      (avg_step (fun z => ?_) zero_le_one (row_hit hH hm U (by omega) x)) ?_
    · by_cases hz : vertex z ∈ U
      · have hR : 0 ≤ R := by unfold R; positivity
        simp only [test,hz,if_true,plan_constant]
        linarith
      · have hh := card_insert_le (vertex z) U
        have hk' : (insert (vertex z) U).card + u ≤ J := by omega
        simp only [test,hz,if_false,zero_mul,add_zero]
        unfold R
        linarith only [ih _ (turn z true) hk',ih _ (turn z false) hk']
    · rw [avg_const,Nat.cast_succ]
      unfold R
      exact le_of_eq (by ring)

theorem pass_set (B : Mask n d) (U : Rows n) (y : Port n) (v : ℕ) (a : Arm n) :
    planAvg B y v (fun b => test (fun _ => 0) U (a++b)) =
      test (fun V => planAvg B y v (test (fun _ => 0) V)) U a := by
  induction a generalizing U with
  | nil => rfl
  | cons i a ih =>
    obtain ⟨z,c⟩ := i
    by_cases hz : vertex z ∈ U <;> simp [test,hz,plan_constant,ih]

theorem collision_bound (hH : 0 ≤ H) (hm : ∀ x z, (draw B x).mass z ≤ H)
    (U : Rows n) (x y : Port n) (hk : U.card+u+v ≤ K) :
    (∑ i ∈ scripts n u v, mass (draw B) x y i *
      (if avoids U (i.1 ++ i.2) then 0 else 1)) ≤ (u+v:ℝ)*(3*K*H) := by
  let f := fun V => planAvg B y v (test (fun _ => 0) V)
  have he : (∑ i ∈ scripts n u v, mass (draw B) x y i *
      (if avoids U (i.1 ++ i.2) then 0 else 1)) = planAvg B x u (test f U) := by
    rw [scripts,sum_product,planAvg]
    refine sum_congr rfl fun a _ => ?_
    unfold f
    rw [← pass_set,planAvg,mul_sum]
    simp only [test_zero,mass,mul_assoc]
  rw [he,add_mul]
  refine test_bound (J := K-v) hH hm (by positivity) f ?_ U x u (by omega) (by omega)
  intro V hV
  simpa only [add_zero] using test_bound (J := K) hH hm le_rfl (fun _ => 0)
    (fun _ _ => le_rfl) V y v (by omega) le_rfl


end Route
end Virial.RandomMatching.Connected
