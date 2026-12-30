import Virial.RandomConnectedExponent

/-!
# Equality of the two variational parameters by switching the first four rows
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window


set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

def block : Finset V := {0,1,2,3}

theorem switch_rows (x : V → ℝ) :
    ∑ i ∈ block, (cross (witness false) true x i)^2 =
    ∑ i ∈ block, (cross (witness true) true x i)^2 := by
  have hs (f : V → ℝ) : (∑ i ∈ block, f i) = f 0 + (f 1 + (f 2 + f 3)) := by
    unfold block
    rw [sum_insert (by decide : (0:V) ∉ ({1,2,3} : Finset V)),
      sum_insert (by decide : (1:V) ∉ ({2,3} : Finset V)),
      sum_insert (by decide : (2:V) ∉ ({3} : Finset V)),sum_singleton]
  rw [hs,hs]
  simp only [cross,gather,Fin.sum_univ_three]
  change (x 0+x 1+x 2)^2+((x 0+x 3+x 4)^2+((x 1+x 3+x 5)^2+(x 2+x 4+x 5)^2)) =
    (x 3+x 4+x 5)^2+((x 1+x 2+x 5)^2+((x 0+x 2+x 4)^2+(x 0+x 1+x 3)^2))
  ring

theorem common_gram (x : V → ℝ) :
    size (cross (witness false) true x) = size (cross (witness true) true x) := by
  have he : ∀ i : V, i ∉ block → ∀ j : F,
      (columnAOut (baseSideIn (i,j))).1 = (columnBOut (baseSideIn (i,j))).1 := by decide +kernel
  unfold size
  rw [← sum_add_sum_compl block,← sum_add_sum_compl block (fun i => (cross (witness true) true x i)^2),
    switch_rows]
  refine congrArg (fun t : ℝ => (∑ i ∈ block, (cross (witness true) true x i)^2) + t) ?_
  refine sum_congr rfl fun i hi => ?_
  apply congrArg (fun t : ℝ => t^2)
  unfold cross gather
  exact sum_congr rfl fun j _ => congrArg x (he i (mem_compl.mp hi) j)

theorem right_suffices {G : Layout} {S : ℝ} (hS : 0 ≤ S)
    (h : ∀ x, (∑ i, x i) = 0 → size (cross G true x) ≤ S * size x) :
    Bound G S := by
  intro s x hx
  cases s
  case true => exact h x hx
  let y := cross G false x
  have hy : ∑ i, y i = 0 := by simp only [y,cross,gather_total,lift_total,hx,mul_zero]
  change size y ≤ _
  rcases (size_nn y).eq_or_lt with hz|hp
  · exact hz.ge.trans (mul_nonneg hS (size_nn _))
  have he : size y = ip x (cross G true y) := by
    rw [transpose]
    simp only [ip,size,Bool.not_true,y,sq]
  have hc : (ip x (cross G true y))^2 ≤ size x * size (cross G true y) :=
    sum_mul_sq_le_sq_mul_sq univ x (cross G true y)
  rw [← he,sq] at hc
  apply le_of_mul_le_mul_right _ hp
  exact hc.trans ((mul_le_mul_of_nonneg_left (h y hy) (size_nn x)).trans_eq (by ring))

theorem norm_transfer (h g : Bool) : normSq (witness h) ≤ normSq (witness g) := by
  have hn : 0 ≤ normSq (witness g) := by linarith [(margin g).1]
  have hu : Bound (witness h) (normSq (witness g)) := by
    apply right_suffices hn
    intro x hx
    have he : size (cross (witness h) true x) = size (cross (witness g) true x) := by
      cases h <;> cases g <;> first | rfl | exact common_gram x | exact (common_gram x).symm
    rw [he]
    exact extremal _ _ _ hx
  refine csSup_le ⟨size (cross (witness h) true testReal)/size testReal,true,testReal,(certificate h).1,rfl⟩ ?_
  rintro _ ⟨s,x,hx,rfl⟩
  rcases (size_nn x).eq_or_lt with hz|hp
  · rw [← hz,div_zero]
    exact hn
  exact (div_le_iff₀ hp).mpr (hu s x hx)

theorem same_parameter (h : Bool) : Sstar = normSq (witness h) := by
  exact le_antisymm (max_le (norm_transfer _ _) (norm_transfer _ _))
    (le_trans (norm_transfer h false) (le_max_left _ _))

end Window
end Virial.RandomMatching.Connected
