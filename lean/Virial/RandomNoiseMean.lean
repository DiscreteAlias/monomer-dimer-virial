import Virial.RandomNoiseTrace

/-! Conditional mean approximation for arbitrary large classes. The two
step matrix includes all turns and permits collisions. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Stein Stein.Forcing
open scoped Fin.NatCast
variable {n r m k d : ℕ} [NeZero k] {P : Law (Pairing n r)}
    {u v : Stub n r → Fin d} {A U w : ℝ}

def expected (P : Law (Pairing n r)) (k : ℕ) :=
  ∑ a ∈ patterns n r k, prob P a

theorem compare_fresh (hr : 3 ≤ r) (hA : 0 ≤ A) (hn : 0 < n)
    (hw : ∀ p, P.mass p = if ∀ x, v (p x) = u x then w else 0)
    (hv : large v A) (ha : A*(2*k:ℕ) ≤ (n:ℝ)) (hf : factor n (2*k) A ≤ 1) :
    (1-factor n (2*k) A)*((2*k:ℕ)*expected P k) ≤ distinctSum u v k ∧
      distinctSum u v k ≤ (2*k:ℕ)*expected P k := by
  rw [expected,← rooted_sum hr,distinctSum,mul_sum]
  have hh (b : Side n r k × Side n r k) (hb : b ∈ paths n r k) :
      (1-factor n (2*k) A) * prob P (spec b.1 b.2) ≤ costWord u v b.1 b.2 ∧
        costWord u v b.1 b.2 ≤ prob P (spec b.1 b.2) := by
    obtain ⟨hs,ht⟩ := mem_paths.mp hb
    rw [costWord_eq hs ht]
    exact product_bound hA hn hw hv _ (slots_card hs) ha hf
  exact ⟨sum_le_sum fun b hb => (hh b hb).1,sum_le_sum fun b hb => (hh b hb).2⟩

theorem turn_bound (r : ℕ) (hA : 0 ≤ A) : turns r * A ≤ base r A := by
  have hr : (r:ℝ) ≤ 2^r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
  have ht : turns r ≤ 2^r * 2^r := by
    rw [turns,Nat.cast_mul]
    exact mul_le_mul hr ((Nat.cast_le.mpr (Nat.sub_le r 1)).trans hr)
      (Nat.cast_nonneg _) (by positivity)
  unfold base
  linarith [mul_le_mul_of_nonneg_right ht hA,show 0 ≤ (2:ℝ)^r*2^r*A by positivity]

theorem mean_trace (b : Budget n r m A U) (hr : 3 ≤ r) (hA : 0 ≤ A)
    (hw : ∀ p, P.mass p = if ∀ x, v (p x) = u x then w else 0)
    (hv : large v A) (hp : ∀ i, pop u i = pop v i) (i : Fin m) :
    |((table v * table u)^(i.val+1)).trace -
      (2*(i.val+1):ℕ) * mean P i| ≤ 2*U^6/n := by
  let j := i.val+1
  have hj : 2*j ≤ 2*m := by unfold j; omega
  have ht : 2*m ≤ 4*m := by omega
  haveI : NeZero j := ⟨by unfold j; omega⟩
  have hb : Blocks P A := ⟨d,u,v,w,hv,hw⟩
  have hm : mean P i = expected P j := rfl
  have h₀ : 0 ≤ mean P i := sum_nonneg fun a _ => Lift.nonneg _ _
  have hm' : mean P i ≤ U^2 :=
    (single_le_sum (f := fun i : Fin m => mean P i)
      (fun _ _ => sum_nonneg fun _ _ => Lift.nonneg _ _) (mem_univ i)).trans (b.first_le hA hb)
  have hn : 0 < (n:ℝ) := by exact_mod_cast b.hn
  have hu := b.pos
  have hz : 0 ≤ factor n (2*j) A := by unfold factor; positivity
  have hF : factor n (2*j) A ≤ factor n (2*m) A := by
    unfold factor
    gcongr
  have hf := compare_fresh hr hA b.hn hw hv (b.type_order hA (hj.trans ht))
    (hF.trans ((b.factor_small hA).trans (by norm_num)))
  have hg := remove_repeats u hv hA b.hn (show j ≤ n by have := b.order_le; omega)
  rw [← hm] at hf
  change |((table v*table u)^j).trace - (2*j:ℕ)*mean P i| ≤ _
  rw [trace_full hp,abs_le]
  have h₁ := b.size_le (2*j) (hj.trans ht)
  have hf' : factor n (2*j) A * ((2*j:ℕ) * mean P i) ≤ 2*U^6/n := by
    rw [le_div_iff₀ hn,mul_right_comm]
    refine (mul_le_mul ((mul_le_mul_of_nonneg_right hF hn.le).trans (b.factor_le hA))
      (mul_le_mul h₁ hm' h₀ hu.le) (by positivity) (by positivity)).trans ?_
    linarith [show 0 ≤ U^6 by positivity]
  have h₂ : 2*((j:ℝ)^2/n)*(turns r*A)^(2*j) ≤ 2*U^6/n := by
    have ha : 0 ≤ turns r*A := mul_nonneg (Nat.cast_nonneg _) hA
    have he := (pow_le_pow_left₀ ha (turn_bound r hA) (2*j)).trans
      ((pow_le_pow_right₀ (one_base r hA) (hj.trans ht)).trans b.grow)
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hn.le
    have h₃ := b.size_le j (by omega)
    refine le_trans (b := 2*U^2*U) ?_ ?_
    · gcongr
    · linarith [pow_le_pow_right₀ b.one (by decide : 3 ≤ 6)]
  constructor <;> linarith [hf.1,hf.2,hg.1,hg.2]

end Virial.RandomMatching.Inverse.Noise
