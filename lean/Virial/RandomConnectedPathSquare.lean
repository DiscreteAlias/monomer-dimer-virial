import Virial.RandomConnectedSharedEnergy
import Virial.RandomConnectedRejected
import Virial.RandomConnectedPhysicalMoment

/-!
# The centered conditional second moment of a physical terminal path count
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

variable {n d u v k : ℕ} {x y : Port n} {F : Prescription n 3} {B : Mask n d}
    {W : Finset (Bool × Fin n)} {P : Law (Pairing n 3)} {A w H : ℝ}

theorem one_cap (hm : ∀ r s, (draw B r).mass s ≤ H)
    (F : Prescription n 3) (W : Finset (Bool × Fin n)) (x y : Port n) (u v : ℕ) :
    oneWord B F W x y u v ≤ 2^(u+v) * H := by
  refine le_trans (b := 2^(u+v) * ∑ i ∈ scripts n u v, fee (draw B) x y i.1 i.2) ?_ ?_
  · rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show family F W x y u v ⊆ scripts n u v from filter_subset _ _)
      (fun i _ _ => mul_nonneg (by positivity) (fee_nn _ _ _ _ _)))
    refine sum_le_sum fun i hi => ?_
    have ht := single_le B (mem_filter.mp hi).2.1
    obtain ⟨ha,hb⟩ := length_pair (mem_filter.mp hi).1
    rw [ha,hb] at ht
    exact ht
  rw [sum_fee]
  exact mul_le_mul_of_nonneg_left
    (read_le _ _ _ _ fun i => read_le _ _ _ _ (hm i)) (by positivity)

theorem raw_cap (hH : 0 ≤ H) (hm : ∀ r s, (draw B r).mass s ≤ H)
    (x y : Port n) (u v : ℕ) :
    raw turn (draw B) x y u v (close (draw B)) ≤ H^2 := by
  let D := draw B
  have he : H^2 = ∑ a ∈ plans (Port n) u, ∑ b ∈ plans (Port n) v,
      wt turn D x a * wt turn D y b * H^2 := by
    simpa only [read,mul_sum,mul_assoc] using
      (show H^2 = read turn D x u (fun _ => read turn D y v (fun _ => H^2)) by
        rw [read_const,read_const])
  conv_rhs => rw [he]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  rw [mul_assoc (_ * _),sq H]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (wt_nn _ _ _ _) (wt_nn _ _ _ _))
  exact mul_le_mul (hm _ _) (follow_le _ _ _ _ fun i => follow_le _ _ _ _ (hm i))
    (follow_nn _ _ _ _ fun i => follow_nn _ _ _ _ fun j => (D i).nonneg j) hH

private theorem transfer {p q a b c δ E X Y : ℝ}
    (hd : 0 ≤ δ) (hc : 0 ≤ c) (h1 : (1-δ)*a ≤ p) (h2 : q ≤ (1+2*δ)*b)
    (h3 : b - 2*c*a + c^2 ≤ E) (hx : a ≤ X) (hy : b ≤ Y) :
    q - 2*c*p + c^2 ≤ E + 2*δ*(Y+c*X) := by
  linarith only [mul_le_mul_of_nonneg_left h1 hc,h2,h3,
    mul_le_mul_of_nonneg_left hx (mul_nonneg hd hc),mul_le_mul_of_nonneg_left hy hd]

theorem conditional_square (hA : 0 ≤ A) (hn : 0 < n)
    (hw : ∀ p, P.mass p = if ∀ i, B.right (p i) = B.left i then w else 0)
    (hl : Noise.large B.right A) (hk : (Residual.sources F).card + 2*(u+v+1) ≤ k)
    (ha : A*k ≤ (n:ℝ)) (hf : k*(A/n*k) ≤ (1:ℝ)/2)
    (hp : 0 < prob P F) (hu : (2:ℝ)^u ≤ n) (hv : (2:ℝ)^v ≤ n)
    (W : Finset (Bool × Fin n)) (x y : Port n) :
    let H := A/n
    let L := (2:ℝ)^(u+v)
    let c := center n u v
    refreshed P F (fun p => ((count F W x y u v p:ℝ) - c)^2) ≤
      L^2 * Fork.energy (kernel turn (draw B)) (feature B) (weights B) x y u v +
      2*c*(L*H*rejected B F W x y u v) + L*H*budget u v A +
      2*(k*(A/n*k))*(L^2 * H^2 + L*H*budget u v A + c*(L*H)) := by
  intro H L c
  have hH : 0 ≤ H := by unfold H; positivity
  have hb : n*H ≤ A := by
    unfold H
    rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  have hm := draw_small B hA hn hl
  have hc : 0 ≤ c := by unfold c center pivotMass; positivity
  obtain ⟨h1,h2⟩ := moment_sandwich hA hn hw hl hk ha hf hp W x y
  have he := energy_comparison hn hH hb hu hv hm F W x y
  have hd := deficit_le hm F W x y u v hH
  have ht := (pair_rate hH hb hu hv hm F W x y).trans
    (add_le_add (mul_le_mul_of_nonneg_left (raw_cap hH hm x y u v) (sq_nonneg L)) le_rfl)
  have hz := Fork.centered_moment P (fun p => (count F W x y u v (force F p):ℝ)) c
  unfold refreshed at h1 h2 ⊢
  rw [hz]
  refine transfer (by positivity) hc h1 h2 ?_ (one_cap hm F W x y u v) ht
  exact he.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*c by positivity))) le_rfl)

end Route
end Virial.RandomMatching.Connected
