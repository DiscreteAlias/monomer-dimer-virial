import Virial.RandomConnectedEnumerate

/-!
# The exact single-reading deficit

An inadmissible or nonextendible reading loses its terminal score.
This loss contains no pairs of paths. The score is bounded by the
largest reciprocal class size, even off the parity support.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

open Residual
variable {n d u v : ℕ} {x y : Port n} {F : Prescription n 3}
    {B : Mask n d} {H : ℝ} {a b : Arm n} {W : Finset (Bool × Fin n)}

def accepts (B : Mask n d) (F : Prescription n 3) (W : Finset (Bool × Fin n))
    (x y : Port n) (i : Duo n) :=
  Legal F x y i.1 i.2 ∧ (∀ j ∈ i.1 ++ i.2, vertex j.1 ∉ W) ∧
    realizes B.left B.right (F ++ code x y i)

def terminal (B : Mask n d) (x y : Port n) (i : Duo n) :=
  score B (finish turn x i.1) (finish turn y i.2)

/-- Incompatible closing classes have zero score before any physical
exclusions. Only a rejected reading of nonzero score incurs a loss. -/
def rejected (B : Mask n d) (F : Prescription n 3) (W : Finset (Bool × Fin n))
    (x y : Port n) (u v : ℕ) :=
  ∑ i ∈ scripts n u v, if accepts B F W x y i ∨ terminal B x y i = 0 then 0 else mass (draw B) x y i

theorem on_support (B : Mask n d) (h : across (x,y)) :
    close (draw B) x y = score B x y := by
  rcases x with ⟨_|_,s⟩ <;> rcases y with ⟨_|_,t⟩ <;>
    simp [across] at h
  · unfold close
    rw [price_lr]
    by_cases he : B.left s = B.right t <;> simp [Noise.edge,score,shade,weights,he]
  · unfold close
    rw [price_rl]
    simp [Noise.edge,score,shade,weights,eq_comm]

theorem single_expansion (B : Mask n d) (F : Prescription n 3) (W : Finset (Bool × Fin n))
    (x y : Port n) (u v : ℕ) :
    oneWord B F W x y u v = 2^(u+v) * ∑ i ∈ scripts n u v,
      if accepts B F W x y i then mass (draw B) x y i * terminal B x y i else 0 := by
  rw [oneWord,family,sum_filter,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  by_cases h : Legal F x y i.1 i.2 ∧ ∀ j ∈ i.1 ++ i.2, vertex j.1 ∉ W
  · rw [if_pos h]
    by_cases ht : realizes B.left B.right (F ++ code x y i)
    · have ha : accepts B F W x y i := ⟨h.1,h.2,ht⟩
      obtain ⟨p,hp,hf⟩ := ht
      obtain ⟨hu,hv⟩ := length_pair hi
      have hc := on_support B (h.1.sides (finish turn x i.1,finish turn y i.2)
        (by simp [bridge]))
      rw [if_pos ha,code,single_fee h.1 hp hf,hu,hv]
      unfold terminal
      rw [← hc]
      rfl
    · have ha : ¬ accepts B F W x y i := fun a => ht a.2.2
      rw [if_neg ha,Residual.price,dif_neg ht,mul_zero]
  · have ha : ¬ accepts B F W x y i := fun a => h ⟨a.1,a.2.1⟩
    rw [if_neg h,if_neg ha,mul_zero]

theorem deficit_eq (B : Mask n d) (F : Prescription n 3) (W : Finset (Bool × Fin n))
    (x y : Port n) (u v : ℕ) :
    loss B F W x y u v = 2^(u+v) * ∑ i ∈ scripts n u v,
      if accepts B F W x y i then 0 else mass (draw B) x y i * terminal B x y i := by
  have he : join turn (draw B) x y u v (score B) =
      ∑ i ∈ scripts n u v, mass (draw B) x y i * terminal B x y i := by
    rw [scripts,sum_product]
    simp only [join,read,mass,terminal,mul_sum,mul_assoc]
  rw [loss,he,single_expansion,← mul_sub,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

theorem deficit_le (hm : ∀ r s, (draw B r).mass s ≤ H)
    (F : Prescription n 3) (W : Finset (Bool × Fin n))
    (x y : Port n) (u v : ℕ) (hH : 0 ≤ H) :
    loss B F W x y u v ≤ 2^(u+v) * H * rejected B F W x y u v := by
  have hs (s t : Port n) : score B s t ≤ H := by
    unfold score
    split
    · let z := mate B.sample s
      have hz := mem_filter.mp (pool_mem B s)
      have ha : across (s,z) := Ne.symm hz.2.1
      have hh : score B s z = weights B (shade B s) :=
        if_pos hz.2.2.symm
      rw [← hh,← on_support B ha]
      exact hm _ _
    · exact hH
  rw [deficit_eq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [rejected,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases ha : accepts B F W x y i
  · simp [ha]
  by_cases ht : terminal B x y i = 0
  · simp [ha,ht]
  rw [if_neg ha,if_neg (not_or.mpr ⟨ha,ht⟩),mul_comm H]
  exact mul_le_mul_of_nonneg_left (hs _ _) (mul_nonneg (wt_nn _ _ _ _) (wt_nn _ _ _ _))

end Route
end Virial.RandomMatching.Connected
