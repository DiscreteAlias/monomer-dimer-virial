import Virial.RandomConnectedEnumerate
import Virial.RandomConnectedRouteFork

/-!
# Centering the two readings

The average of the second reading is exactly the first marginal. A
separable terminal contrast therefore produces the shared-tree energy
without a first-order mixing term.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

variable (T : X → Bool → X) (D : X → Law X)
variable (x y : X) (u v : ℕ)

theorem replay_avg (g : X → X → ℝ) :
    ∑ a ∈ plans X u, ∑ b ∈ plans X v,
      wt T D x a * wt T D y b * replay T D x y a b g = join T D x y u v g := by
  have he (a : Plan X) : ∑ b ∈ plans X v, wt T D y b * replay T D x y a b g =
      follow T D x a (fun i => read T D y v (g i)) := by
    conv_rhs =>
      arg 5
      ext i
      rw [← follow_avg]
    simp_rw [mul_comm (wt T D y _)]
    simp only [replay,follow_sum,follow_mul]
  simp only [mul_assoc,← mul_sum,he,follow_avg,join]

theorem follow_shift (a : Plan X) (f : X → ℝ) (c : ℝ) :
    follow T D x a (fun i => f i - c) = follow T D x a f - c := by
  simp only [sub_eq_add_neg,follow_add,follow_one]

theorem center_raw (g : X → X → ℝ) (c : ℝ) :
    raw T D x y u v (fun i j => g i j - c) =
      raw T D x y u v g - 2*c*join T D x y u v g + c^2 := by
  have hc : c^2 = ∑ a ∈ plans X u, ∑ b ∈ plans X v, wt T D x a * wt T D y b * c^2 := by
    simpa only [read,mul_sum,mul_assoc] using
      (show c^2 = read T D x u (fun _ => read T D y v (fun _ => c^2)) by rw [read_const,read_const])
  have h1 := replay_avg T D x y u v g
  have h2 : join T D x y u v g =
      ∑ a ∈ plans X u, ∑ b ∈ plans X v,
        wt T D x a * wt T D y b * g (finish T x a) (finish T y b) := by
    simp only [join,read,mul_sum,mul_assoc]
  conv_rhs =>
    rw [show 2*c*join T D x y u v g =
      c*join T D x y u v g + c*join T D x y u v g by ring, hc]
    lhs
    rhs
    lhs
    rw [← h1]
  rw [h2]
  simp only [raw,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [replay,follow_shift]
  ring

variable {I : Type} [Fintype I]

def contrast (f : I → X → ℝ) (w : I → ℝ) (s t : X) :=
  ∑ i, f i s * f i t * w i

theorem replay_contrast (a b : Plan X) (f : I → X → ℝ) (w : I → ℝ) :
    replay T D x y a b (contrast f w) =
      ∑ i, follow T D x a (f i) * follow T D y b (f i) * w i := by
  have hm (i : I) (s : X) : follow T D y b (fun t => f i s * f i t * w i) =
      f i s * follow T D y b (f i) * w i := by
    rw [follow_mul]
    conv_lhs =>
      lhs
      arg 5
      ext t
      rw [mul_comm]
    rw [follow_mul]
    ring
  simp only [replay,contrast,follow_sum,hm,follow_mul]

private theorem grid {Y Z : Type} (s : Finset Y) (t : Finset Z) (h : Y → ℝ) (k : Z → ℝ)
    (c : ℝ) : c * (∑ i ∈ s, h i) * (∑ j ∈ t, k j) =
      ∑ i ∈ s, ∑ j ∈ t, c * h i * k j := by
  rw [mul_sum,sum_mul]
  simp only [mul_sum]

theorem raw_energy (f : I → X → ℝ) (w : I → ℝ) :
    raw T D x y u v (contrast f w) =
      Fork.energy (kernel T D) f w x y u v := by
  unfold raw
  simp_rw [replay_contrast]
  simp only [contrast,grid]
  unfold Fork.energy
  simp_rw [pair_eq]
  simp only [grid]
  conv_lhs =>
    arg 2
    ext a
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs =>
    arg 2
    ext a
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

end Route
end Virial.RandomMatching.Connected
