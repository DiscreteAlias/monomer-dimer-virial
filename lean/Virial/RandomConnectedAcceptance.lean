import Virial.RandomConnectedExtension
import Virial.RandomConnectedRejected

/-!
# Collision-free positive readings are legal under the endpoint parity condition
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

open Residual
variable {n d : ℕ} {x y z : Port n} {B : Mask n d} {U : Rows n}
    {F : Prescription n 3} {a b : Arm n}

theorem outside_rows (h : avoids U a) (i) (hi : i ∈ a) : vertex i.1 ∉ U := by
  induction a generalizing U with
  | nil => simp at hi
  | cons j a ih =>
    obtain ⟨z,c⟩ := j
    rw [avoids] at h
    rcases List.mem_cons.mp hi with rfl|hi
    · exact h.1
    exact fun he => ih h.2 hi (mem_insert.mpr (.inr he))

theorem simple_rows (h : avoids U a) :
    (a.map (fun i => vertex i.1)).Nodup := by
  induction a generalizing U with
  | nil => simp
  | cons j a ih =>
    obtain ⟨z,c⟩ := j
    rw [avoids] at h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2⟩
    intro he
    obtain ⟨i,hi,he'⟩ := List.mem_map.mp he
    exact outside_rows h.2 i hi (mem_insert.mpr (.inl he'))

theorem exclusive (h : avoids U a) (i) (hi : i ∈ a) (j) (hj : j ∈ a)
    (he : vertex j.1 = vertex i.1) : j = i := by
  induction a generalizing U with
  | nil => simp at hi
  | cons k a ih =>
    obtain ⟨z,c⟩ := k
    rw [avoids] at h
    rcases List.mem_cons.mp hi with rfl|hi <;> rcases List.mem_cons.mp hj with rfl|hj
    · rfl
    · exact (outside_rows h.2 j hj (mem_insert.mpr (.inl he))).elim
    · exact (outside_rows h.2 i hi (mem_insert.mpr (.inl he.symm))).elim
    exact ih h.2 hi hj

def side : Bool → ℕ → Bool
  | s, 0 => s
  | s, u+1 => side (!s) u

theorem side_end (hw : wt turn (draw B) x a ≠ 0) :
    (finish turn x a).1 = side x.1 a.length := by
  induction a generalizing x with
  | nil => rfl
  | cons i a ih =>
    obtain ⟨z,c⟩ := i
    obtain ⟨ha,_,ht⟩ := fresh_draw hw
    have hz : z.1 = !x.1 := by
      change x.1 ≠ z.1 at ha
      revert ha
      cases x.1 <;> cases z.1 <;> decide
    rw [finish,ih ht,List.length_cons,side]
    change side z.1 _ = _
    rw [hz]

theorem accepted {u v : ℕ} {i : Duo n} (h : Room B F U x y)
    (hp : side x.1 u ≠ side y.1 v) (hi : i ∈ scripts n u v)
    (hs : avoids U (i.1++i.2)) (hw : mass (draw B) x y i ≠ 0)
    (hc : terminal B x y i ≠ 0) : accepts B F U x y i := by
  obtain ⟨hu,hv⟩ := length_pair hi
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hw
  have ha : across (finish turn x i.1,finish turn y i.2) := by
    change (finish turn x i.1).1 ≠ (finish turn y i.2).1
    rw [side_end hl,side_end hr,hu,hv]
    exact hp
  have ht : shade B (finish turn y i.2) = shade B (finish turn x i.1) := by
    by_contra he
    exact hc (if_neg (Ne.symm he))
  have hv' := both_arms h hs hl hr ha ht
  refine ⟨⟨hv'.sides,h.apart,simple_rows hs,?_,hv'.unique,hv'.fresh⟩,outside_rows hs,hv'.fit⟩
  intro j hj
  have he := outside_rows hs j hj
  exact ⟨fun eq => he (eq.symm ▸ h.left),fun eq => he (eq.symm ▸ h.right),exclusive hs j hj⟩


theorem rejected_bound {u v K : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hm : ∀ x z, (draw B x).mass z ≤ H) (h : Room B F U x y)
    (hp : side x.1 u ≠ side y.1 v) (hk : U.card+u+v ≤ K) :
    rejected B F U x y u v ≤ (u+v:ℝ)*(3*K*H) := by
  refine le_trans ?_ (collision_bound hH hm U x y hk)
  refine sum_le_sum fun i hi => ?_
  have h0 : 0 ≤ mass (draw B) x y i := mul_nonneg (wt_nn _ _ _ _) (wt_nn _ _ _ _)
  by_cases hs : avoids U (i.1++i.2)
  · rw [if_pos hs,mul_zero]
    by_cases hw : mass (draw B) x y i = 0
    · simp [hw]
    have ho : accepts B F U x y i ∨ terminal B x y i = 0 :=
      or_iff_not_imp_right.mpr (accepted h hp hi hs hw)
    rw [if_pos ho]
  rw [if_neg hs,mul_one]
  split
  · exact h0
  exact le_rfl


end Route
end Virial.RandomMatching.Connected

