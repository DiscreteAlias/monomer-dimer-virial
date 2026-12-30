import Virial.RandomConnectedAvoid

/-!
# Extending a typed frozen pairing by a fresh physical edge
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

def Free (F : Prescription n 3) (x : Port n) :=
  ∀ e ∈ F, x ≠ (false,e.1) ∧ x ≠ (true,e.2)

def New (F : Prescription n 3) (e : Stub n 3 × Stub n 3) :=
  ∀ r ∈ F, r.1 ≠ e.1 ∧ r.2 ≠ e.2

structure Room (B : Mask n d) (F : Prescription n 3) (U : Rows n) (x y : Port n) : Prop where
  fit : realizes B.left B.right F
  covered : ∀ e ∈ F, vertex (false,e.1) ∈ U ∧ vertex (true,e.2) ∈ U
  left : vertex x ∈ U
  right : vertex y ∈ U
  apart : vertex x ≠ vertex y
  start : Free F x
  stop : Free F y

theorem Room.flip (h : Room B F U x y) : Room B F U y x :=
  ⟨h.fit,h.covered,h.right,h.left,h.apart.symm,h.stop,h.start⟩

theorem extend_real (hr : realizes B.left B.right F)
    {e : Stub n 3 × Stub n 3} (hf : New F e) (ht : B.right e.2 = B.left e.1) :
    realizes B.left B.right (e::F) := by
  obtain ⟨p,hp,h⟩ := hr
  refine ⟨step p e.1 e.2,?_,?_⟩
  · intro i
    have hty : B.left (p.symm e.2) = B.left e.1 := by
      rw [← hp,p.apply_symm_apply,ht]
    change B.right (p (Equiv.swap e.1 (p.symm e.2) i)) = _
    refine (hp _).trans ?_
    by_cases hi : i = e.1
    · rw [hi,Equiv.swap_apply_left,hty]
    by_cases hi' : i = p.symm e.2
    · rw [hi',Equiv.swap_apply_right,hty]
    rw [Equiv.swap_apply_of_ne_of_ne hi hi']
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|hs
    · exact step_hits _ _ _
    obtain ⟨hx,hy⟩ := hf r hs
    rw [step_keeps p hx (by rw [h _ hs]; exact hy),h _ hs]

theorem free_new (hx : Free F x) (hz : Free F z) (ha : across (x,z)) :
    New F (orient (x,z)) := by
  intro e he
  have h := hx e he
  have k := hz e he
  rcases x with ⟨_|_,i⟩ <;> rcases z with ⟨_|_,j⟩ <;>
    simp [across,orient] at ha h k ⊢ <;> constructor <;> apply Ne.symm <;> assumption

theorem left_right (ha : across (x,z)) (ht : shade B z = shade B x) :
    B.right (orient (x,z)).2 = B.left (orient (x,z)).1 := by
  rcases x with ⟨_|_,i⟩ <;> rcases z with ⟨_|_,j⟩ <;>
    simp [across,orient,shade] at ha ht ⊢ <;> first | exact ht | exact ht.symm

theorem free_cons {t : Port n} (ht : Free F t) (hx : t ≠ x) (hz : t ≠ z)
    (ha : across (x,z)) : Free (orient (x,z)::F) t := by
  intro e he
  rcases List.mem_cons.mp he with rfl|hf
  · rcases x with ⟨_|_,i⟩ <;> rcases z with ⟨_|_,j⟩ <;>
      simp [across,orient] at ha ⊢ <;> exact ⟨by assumption,by assumption⟩
  exact ht e hf

theorem Room.outside (h : Room B F U x y) (hz : vertex z ∉ U) : Free F z := by
  intro e he
  obtain ⟨hl,hr⟩ := h.covered e he
  exact ⟨fun eq => hz (eq.symm ▸ hl),fun eq => hz (eq.symm ▸ hr)⟩

theorem Room.advance (h : Room B F U x y) (hz : vertex z ∉ U) (c : Bool)
    (ha : across (x,z)) (ht : shade B z = shade B x) :
    Room B (orient (x,z)::F) (insert (vertex z) U) (turn z c) y := by
  have hne : vertex z ≠ vertex x := fun he => hz (he.symm ▸ h.left)
  have hne' : vertex z ≠ vertex y := fun he => hz (he.symm ▸ h.right)
  refine ⟨extend_real h.fit (free_new h.start (h.outside hz) ha) (left_right ha ht),?_,
    mem_insert_self ..,mem_insert.mpr (.inr h.right),hne',?_,?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl|he
    · have hx := h.left
      rcases x with ⟨_|_,i⟩ <;> rcases z with ⟨_|_,j⟩ <;>
        simp [across,orient] at ha ⊢ <;> exact Or.inr hx
    exact ⟨mem_insert.mpr (.inr (h.covered _ he).1),mem_insert.mpr (.inr (h.covered _ he).2)⟩
  · exact free_cons (t := turn z c) (h.outside (z := turn z c) hz) (fun he => by
      have hh := congrArg vertex he
      exact hne hh) (exits z c).1 ha
  exact free_cons h.stop (fun he => h.apart (congrArg vertex he.symm))
    (fun he => hne' (congrArg vertex he.symm)) ha


end Route
end Virial.RandomMatching.Connected

