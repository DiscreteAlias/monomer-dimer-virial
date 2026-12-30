import Virial.RandomConnectedCycleMoment

/-!
# Polynomial costs at one and two returns
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

open Search
variable {n k t : ℕ} {p : Pairing n 3} {a : Prescription n 3} {A : ℝ}
variable {P : Law (Pairing n 3)} {j d : ℕ}
  {R : Finset (Port n × List Bool)} {S : Pairing n 3 → Finset (EdgeSet n 3)}

variable {B C b u : ℝ} {U : EdgeSet n 3}

theorem script_price (hA : 0 ≤ A) (hu : U.card ≤ k) :
    ((tested U j).card:ℝ) * (j*(A*k/n)) ≤
      (k:ℝ)*(j*(A*k)) * (2^j/n) := by
  have hx : (tested U j).card ≤ k*2^j :=
    (tested_card _ _).trans (Nat.mul_le_mul_right _ hu)
  have he : ((tested U j).card:ℝ) ≤ (k:ℝ)*2^j := by exact_mod_cast hx
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (j:ℝ)*(A*k/n))).trans_eq (by ring)

theorem many_rate {m : ℕ} (hu : 0 ≤ u) (hs : u ≤ 1) (hb : 0 ≤ b)
    (hc : 0 ≤ C) (hh : m*u ≤ C*b) (hl : b*u ≤ B) :
    bill 1 m 2 u ≤ 8*C*(2+C*B)*b := by
  calc
    _ = 8*(m*u)*(2*u+(m*u)*u) := by unfold bill; ring
    _ ≤ 8*(C*b)*(2+C*B) := by
      have ht := (mul_le_mul_of_nonneg_right hh hu).trans
        ((mul_assoc C b u).le.trans (mul_le_mul_of_nonneg_left hl hc))
      refine mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num)) ?_ (by positivity) (by positivity)
      linarith
    _ = _ := by ring

theorem raw_rate {m : ℕ} (hu : 0 ≤ u) (hb : 0 ≤ b) (hc : 0 ≤ C)
    (hh : m*u ≤ C*b) :
    bill (1+d) m 1 u ≤ 4*C*(2+C)*(4:ℝ)^d*(1+b)^2 := by
  let z := (2:ℝ)^d*(1+b)
  have hz : 1 ≤ (2:ℝ)^d := one_le_pow₀ (by norm_num)
  have he : b ≤ z := by unfold z; nlinarith
  have hf : 2^d ≤ z := by unfold z; nlinarith
  have h1 := hh.trans (mul_le_mul_of_nonneg_left he hc)
  have h2 : (2:ℝ)^(1+d)+m*u ≤ (2+C)*z := by rw [pow_add]; linarith
  calc
    _ = 4*(m*u)*(2^(1+d)+m*u) := by unfold bill; ring
    _ ≤ 4*(C*z)*((2+C)*z) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity)
        (by unfold z; positivity)
    _ = _ := by
      rw [show (4:ℝ)^d = (2^d)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
      unfold z
      ring

theorem irregular_rate {m : ℕ} {c : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) (hc : 0 ≤ C)
    (hh : m*u ≤ C*b) (he : c^2 ≤ B*(1+b)^2) :
    4*(4^(1+d)+c^2+bill (1+d) m 1 u) ≤
      4*(4+B+4*C*(2+C))*4^d*(1+b)^2 := by
  have hw : 1 ≤ (4:ℝ)^d := one_le_pow₀ (by norm_num)
  have hl : c^2 ≤ B*(1+b)^2*4^d :=
    he.trans (le_mul_of_one_le_right ((sq_nonneg _).trans he) hw)
  have hz : 4^(1+d) ≤ (4:ℝ)*4^d*(1+b)^2 := by
    rw [pow_add,pow_one]
    exact le_mul_of_one_le_right (by positivity) (by nlinarith)
  linarith only [hl,hz,raw_rate (d := d) hu hb hc hh]

end Window
end Virial.RandomMatching.Connected
