import Virial.RandomConnectedPathSquare
import Virial.RandomConnectedEnergyScale

/-!
# The path estimate with all path-pair terms discharged

The two analytic inputs are a one-route mixing estimate and a bound
on the probability of rejection of a single script. No pair-enumeration
or joint-moment hypothesis occurs in the statement.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

variable {n d u v l k : ℕ} {B : Mask n d} {F : Prescription n 3}
  {P : Law (Pairing n 3)} {A w Q t M D J : ℝ}

theorem weights_le (hA : 0 ≤ A) (hn : 0 < n) (hl : Noise.large B.right A) :
    ∑ i, weights B i ≤ (d:ℝ)*A/n := by
  have he (i : Fin d) : weights B i ≤ A/n := by
    by_cases hi : ∃ x, B.right x = i
    · obtain ⟨x,rfl⟩ := hi
      simpa [weights,Noise.edge] using (Noise.edge_small B.right hl hA hn x x).2
    have hne (x) : B.right x ≠ i := fun h => hi ⟨x,h⟩
    have hp : Noise.pop B.right i = 0 := by simp [Noise.pop,hne]
    rw [weights,hp,inv_zero]
    positivity
  refine (sum_le_sum (s := univ) (fun i _ => he i)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_div_assoc]

def rateConstant (u v k d : ℕ) (A Q D J : ℝ) :=
  ((d:ℝ)*A)^2*D^2*J + (2*A*Q + 2*A*budget u v A + 2*(k:ℝ)^2*A*(A^2+A))

theorem terminal_rate (hA : 0 ≤ A) (hn : 0 < n)
    (hw : ∀ p, P.mass p = if ∀ i, B.right (p i) = B.left i then w else 0)
    (hl : Noise.large B.right A) (hk : (Residual.sources F).card + 2*(u+v+1) ≤ k)
    (ha : A*k ≤ (n:ℝ)) (hf : k*(A/n*k) ≤ (1:ℝ)/2)
    (hp : 0 < prob P F) (hu : (2:ℝ)^u ≤ n) (hv : (2:ℝ)^v ≤ n)
    (W : Finset (Bool × Fin n)) (x y : Port n)
    (ht : 0 ≤ t) (hD : M^2 ≤ D) (hg : D + M^2 ≤ 2*D*t^2)
    (hm : ∀ i, Fork.Mixed (kernel turn (draw B)) (feature B i) t M l)
    (hu' : u ≤ l) (hv' : v ≤ l) (hj : (2*t^2)^(u+v) ≤ J*n)
    (hQ : n*rejected B F W x y u v ≤ Q) :
    refreshed P F (fun p => ((count F W x y u v p:ℝ) - center n u v)^2) ≤
      2^(u+v)/(n:ℝ) * rateConstant u v k d A Q D J := by
  let L := (2:ℝ)^(u+v)
  let c := center n u v
  let X := L/n
  let H := A/n
  have h0 : 0 < (n:ℝ) := by positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hx : 0 ≤ X := by unfold X; positivity
  have hxn : X ≤ n := by
    unfold X L
    rw [div_le_iff₀ h0,pow_add]
    exact mul_le_mul hu hv (by positivity) h0.le
  have hc' : c ≤ X := by
    change L * ((n:ℝ)*3)⁻¹ ≤ L/n
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hL h0 (by linarith)
  have hr : 0 ≤ rejected B F W x y u v := by
    refine sum_nonneg fun i _ => ?_
    split
    · exact le_rfl
    exact mul_nonneg (wt_nn _ _ _ _) (wt_nn _ _ _ _)
  have he := scaled_energy hn x y ht hD hg (weights_nn B)
    (weights_le hA hn hl) hm hu' hv' hj
  have ht' := scale_cost hx hxn hc' (show L*H = A*X by unfold H X; ring)
    hA (Nat.cast_nonneg k) (show 0 ≤ budget u v A by unfold budget returnFactor; positivity)
    hQ hr hf h0
  have hh := conditional_square hA hn hw hl hk ha hf hp hu hv W x y
  dsimp only at hh
  refine hh.trans ?_
  unfold rateConstant
  rw [mul_add ((2:ℝ)^(u+v)/n)]
  simpa only [L,c,X,H,mul_pow,add_assoc] using (add_le_add he ht')

end Route
end Virial.RandomMatching.Connected
