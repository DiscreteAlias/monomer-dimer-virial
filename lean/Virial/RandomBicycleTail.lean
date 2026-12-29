import Virial.RandomBicycleRoot

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Explore
open Overlap Inverse.Lift Inverse.Estimation

variable {k N r b : ℕ} {u v : Stub (sheets N) → Fin b}
    {P : Law (Pairing (sheets N) 9)}

theorem tilted_tail (hu : Uniform P u v N) (hn : 0 < N) (hr : 0 < r)
    (h : (4096:ℝ) ≤ reward k N) :
    reward k N^(r+1) * totalStrips N u v k r ≤
      (48*N:ℝ) * (4096^r * (512 * pace k k)) := by
  let K := network hu hn
  let f := fun (a : Datum (sheets N)) (w : Vertex (sheets N)) =>
    (4096:ℝ)^r * bill K k a ∅ {w} (pack w (slots a.2 a.1 w))
  unfold totalStrips
  rw [mul_sum]
  calc
    _ ≤ ∑ a ∈ strips (sheets N) k r, ∑ w ∈ vertices a.2 a.1, f a w := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨w,hw⟩ := occupied ha hr
      rw [← network_cost hu hn]
      have hx (i : Vertex (sheets N)) (_ : i ∈ vertices a.2 a.1) : 0 ≤ f a i :=
        mul_nonneg (show (0:ℝ) ≤ 4096^r by positivity) (bill_pos _ _ _ _ _ _)
      exact (root_tail K hr h ha w).trans (single_le_sum hx hw)
    _ = ∑ w, ∑ a ∈ (strips (sheets N) k r).filter (fun a => w ∈ vertices a.2 a.1), f a w := by
      simp only [sum_filter]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_filter]
      exact sum_congr (by ext; simp) (fun _ _ => rfl)
    _ ≤ ∑ _w : Vertex (sheets N), (4096:ℝ)^r * (512 * pace k k) := by
      refine sum_le_sum fun w _ => ?_
      unfold f
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (rooted K hn w k r) (by positivity)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_univ]
      simp only [Vertex,Fintype.card_sum,Fintype.card_fin,sheets]
      push_cast
      ring

def denom (k : ℕ) := (512:ℝ)^2 * ((k:ℝ)+1)^4
def budget (r k : ℕ) := (48:ℝ)*4096^r * 512 * (2*k+1:ℝ) * denom k ^ (r+1)

theorem reward_eq (k N : ℕ) : reward k N = (N:ℝ)/denom k := by
  unfold reward bend denom
  congr 1
  ring

theorem tail (hu : Uniform P u v N) (hn : 0 < N) (hr : 0 < r)
    (h : (4096:ℝ) ≤ reward k N) :
    totalStrips N u v k r ≤ budget r k * (8:ℝ)^k / (N:ℝ)^r := by
  have ht := tilted_tail hu hn hr h
  have hy := yield_pos k N hn
  have hd : 0 < denom k := by unfold denom; positivity
  have hN : (0:ℝ) < N := by positivity
  refine le_of_mul_le_mul_left (ht.trans (le_of_eq ?_)) (pow_pos hy (r+1))
  rw [reward_eq,div_pow,pow_succ (N:ℝ),pace,budget]
  field_simp
  <;> ring

end Virial.RandomMatching.Bicycle.Explore
