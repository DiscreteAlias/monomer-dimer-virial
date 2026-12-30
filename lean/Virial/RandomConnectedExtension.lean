import Virial.RandomConnectedRoom

/-!
# Building a fresh, extendible word in exposure order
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

structure Extends (B : Mask n d) (F : Prescription n 3) (l : Links n) : Prop where
  sides : ∀ e ∈ l, across e
  unique : ((l.map orient).map Prod.fst).Nodup
  fresh : Disjoint (sources (l.map orient)) (sources F)
  fit : realizes B.left B.right (F ++ l.map orient)

theorem nothing (hr : realizes B.left B.right F) : Extends B F [] := by
  refine ⟨by simp,by simp,by simp [sources],?_⟩
  simpa using hr

theorem prepend {l : Links n} {e : Step n} (ha : across e) (hn : New F (orient e))
    (h : Extends B (orient e::F) l) : Extends B F (e::l) := by
  have hd := disjoint_left.mp h.fresh
  refine ⟨?_,?_,?_,?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|hm
    · exact ha
    exact h.sides _ hm
  · rw [List.map_cons,List.map_cons,List.nodup_cons]
    refine ⟨fun hx => hd (List.mem_toFinset.mpr hx) ?_,h.unique⟩
    exact mem_sources.mpr ⟨_,List.mem_cons_self ..,rfl⟩
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨r,hr,rfl⟩ := mem_sources.mp hi
    rw [List.map_cons] at hr
    rcases List.mem_cons.mp hr with rfl|hr
    · obtain ⟨s,hs,hs'⟩ := mem_sources.mp hj
      exact (hn s hs).1 hs'
    apply hd (mem_sources.mpr ⟨_,hr,rfl⟩)
    obtain ⟨s,hs,hs'⟩ := mem_sources.mp hj
    exact mem_sources.mpr ⟨_,List.mem_cons_of_mem _ hs,hs'⟩
  · obtain ⟨p,hp,hf⟩ := h.fit
    refine ⟨p,hp,fun r hr => hf r ?_⟩
    simp only [List.map_cons,List.mem_append,List.mem_cons] at hr ⊢
    tauto

theorem Room.join_tips (h : Room B F U x y) (ha : across (x,y)) (ht : shade B y = shade B x) :
    Extends B F [(x,y)] := by
  have hn := free_new h.start h.stop ha
  exact prepend ha hn (nothing (extend_real h.fit hn (left_right ha ht)))

theorem fresh_draw {c : Bool} (hw : wt turn (draw B) x ((z,c)::a) ≠ 0) :
    across (x,z) ∧ shade B z = shade B x ∧ wt turn (draw B) (turn z c) a ≠ 0 := by
  rw [wt] at hw
  obtain ⟨hm,ht⟩ := mul_ne_zero_iff.mp hw
  have hz : z ∈ pool B x := by
    by_contra h
    simp [draw,Noise.uniform,h] at hm
  have hp := (mem_filter.mp hz).2
  exact ⟨hp.1.symm,hp.2,ht⟩


theorem second_arm (h : Room B F U x y) (hb : avoids U b) (hw : wt turn (draw B) y b ≠ 0)
    (ha : across (x,finish turn y b)) (ht : shade B (finish turn y b) = shade B x) :
    Extends B F (edges y b ++ [(x,finish turn y b)]) := by
  induction b generalizing U F y with
  | nil => exact h.join_tips ha ht
  | cons i b ih =>
    obtain ⟨z,c⟩ := i
    rw [avoids] at hb
    obtain ⟨hs,hz,hw'⟩ := fresh_draw hw
    have h' := h.flip.advance hb.1 c hs hz
    exact prepend hs (free_new h.stop (h.outside hb.1) hs)
      (ih h'.flip hb.2 hw' ha ht)

theorem both_arms (h : Room B F U x y) (hs : avoids U (a++b))
    (hw : wt turn (draw B) x a ≠ 0) (hw' : wt turn (draw B) y b ≠ 0)
    (ha : across (finish turn x a,finish turn y b))
    (ht : shade B (finish turn y b) = shade B (finish turn x a)) :
    Extends B F (bridge x y a b) := by
  induction a generalizing U F x with
  | nil => exact second_arm h hs hw' ha ht
  | cons i a ih =>
    obtain ⟨z,c⟩ := i
    rw [List.cons_append,avoids] at hs
    obtain ⟨hd,hz,hw''⟩ := fresh_draw hw
    have h' := h.advance hs.1 c hd hz
    exact prepend hd (free_new h.start (h.outside hs.1) hd)
      (ih h' hs.2 hw'' ha ht)


end Route
end Virial.RandomMatching.Connected

