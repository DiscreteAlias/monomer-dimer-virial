import Virial.RandomConnectedPhysical

/-! # Physical words recover the full ordered scripts including the last turns -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

variable {n : ℕ} {x x' y y' : Port n} {a a' b b' : Arm n}

theorem decode_edge (h : across (x,y)) (h' : across (x',y')) (hx : x.1 = x'.1)
    (he : orient (x,y) = orient (x',y')) : x = x' ∧ y = y' := by
  rcases x with ⟨_|_,x⟩ <;> rcases x' with ⟨_|_,x'⟩ <;>
    rcases y with ⟨_|_,y⟩ <;> rcases y' with ⟨_|_,y'⟩ <;>
    simp_all [across,orient,and_comm]

theorem final_side (ha : a.length = a'.length) (hx : x.1 = x'.1)
    (h : ∀ e ∈ edges x a, across e) (h' : ∀ e ∈ edges x' a', across e) :
    (finish turn x a).1 = (finish turn x' a').1 := by
  induction a generalizing a' x x' with
  | nil =>
    have hh : a' = [] := List.eq_nil_of_length_eq_zero ha.symm
    subst a'; exact hx
  | cons i a ih =>
    obtain ⟨z,c⟩ := i
    cases a' with
    | nil => simp at ha
    | cons i' l =>
      obtain ⟨w,f⟩ := i'
      rw [edges] at h h'
      have h1 : x.1 ≠ z.1 := h _ (List.mem_cons_self ..)
      have h2 : x'.1 ≠ w.1 := h' _ (List.mem_cons_self ..)
      have hi : z.1 = w.1 := by
        rw [hx] at h1
        exact (by decide : ∀ i j k : Bool, i ≠ j → i ≠ k → j = k) _ _ _ h1 h2
      rw [finish,finish]
      exact ih (a' := l) (x := turn z c) (x' := turn w f) (Nat.succ.inj ha) (show (turn z c).1 = (turn w f).1 from hi)
        (fun e he => h e (List.mem_cons_of_mem _ he))
        (fun e he => h' e (List.mem_cons_of_mem _ he))

theorem decode_arm (hx : x.1 = x'.1)
    (h : ∀ e ∈ edges x a, across e) (h' : ∀ e ∈ edges x' a', across e)
    (he : (edges x a).map orient = (edges x' a').map orient)
    (ht : finish turn x a = finish turn x' a') : x = x' ∧ a = a' := by
  induction a generalizing a' x x' with
  | nil =>
    cases a' with
    | nil => exact ⟨ht,rfl⟩
    | cons i a => obtain ⟨z,c⟩ := i; simp [edges] at he
  | cons i a ih =>
    obtain ⟨z,c⟩ := i
    cases a' with
    | nil => simp [edges] at he
    | cons i' l =>
      obtain ⟨w,f⟩ := i'
      rw [edges] at h h'
      rw [edges,edges,List.map_cons,List.map_cons,List.cons.injEq] at he
      obtain ⟨rfl,rfl⟩ := decode_edge (h _ (List.mem_cons_self ..))
        (h' _ (List.mem_cons_self ..)) hx he.1
      obtain ⟨he',rfl⟩ := ih (show (turn z c).1 = (turn z f).1 from rfl)
        (fun e h0 => h e (List.mem_cons_of_mem _ h0))
        (fun e h0 => h' e (List.mem_cons_of_mem _ h0)) he.2 ht
      have hb : c = f := by
        by_contra hn
        have hh : c = !f := (by decide : ∀ c f : Bool, c ≠ f → c = !f) _ _ hn
        rw [hh] at he'
        exact (exits z f).2 he'
      subst f
      exact ⟨rfl,rfl⟩

theorem split_list {Y : Type} {a b c d : List Y} (hl : a.length = c.length)
    (he : a ++ b = c ++ d) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
    have hc : c = [] := List.eq_nil_of_length_eq_zero hl.symm
    subst c; exact ⟨rfl,he⟩
  | cons i a ih =>
    cases c with
    | nil => simp at hl
    | cons j c =>
      rw [List.cons_append,List.cons_append,List.cons.injEq] at he
      obtain ⟨rfl,rfl⟩ := ih (Nat.succ.inj hl) he.2
      rw [he.1]
      exact ⟨rfl,rfl⟩

theorem edge_len (x : Port n) (a : Arm n) : ((edges x a).map orient).length = a.length := by
  induction a generalizing x with
  | nil => rfl
  | cons j a ih =>
    obtain ⟨z,c⟩ := j
    rw [edges,List.map_cons,List.length_cons,ih,List.length_cons]

theorem path_injective {F : Prescription n 3} (h : Legal F x y a b) (h' : Legal F x y a' b')
    (ha : a.length = a'.length) (hb : b.length = b'.length)
    (he : path x y a b = path x y a' b') : a = a' ∧ b = b' := by
  have hl (e) (hm : e ∈ edges x a) := h.sides e (List.mem_append.mpr (.inl hm))
  have hl' (e) (hm : e ∈ edges x a') := h'.sides e (List.mem_append.mpr (.inl hm))
  have hr (e) (hm : e ∈ edges y b) := h.sides e
    (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hm))))
  have hr' (e) (hm : e ∈ edges y b') := h'.sides e
    (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hm))))
  simp only [path,bridge,List.map_append] at he
  obtain ⟨h1,h2⟩ := split_list (by rw [edge_len,edge_len,ha]) he
  obtain ⟨h3,h4⟩ := split_list (by rw [edge_len,edge_len,hb]) h2
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at h4
  have hm := h.sides (finish turn x a,finish turn y b) (by simp [bridge])
  have hm' := h'.sides (finish turn x a',finish turn y b') (by simp [bridge])
  obtain ⟨hu,hv⟩ := decode_edge hm hm' (final_side ha rfl hl hl') h4
  exact ⟨(decode_arm rfl hl hl' h1 hu).2,(decode_arm rfl hr hr' h3 hv).2⟩

end Route
end Virial.RandomMatching.Connected
