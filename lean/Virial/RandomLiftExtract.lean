import Virial.RandomLiftRing
import Virial.RandomLiftWalks

/-! Extracting a simple cyclic word from a minimal nonempty closed set. -/
noncomputable section
open Finset
open scoped Classical Fin.NatCast
namespace Virial.RandomMatching.Inverse.Lift
open Inventory

variable {n k : ℕ} {s : Edges n}

theorem infinite_path (hc : ClosedRows (transposePair n) s) (he : s.Nonempty) :
    ∃ a : ℕ → Row n, ∀ i, link s (a i) (a (i+1)) ∧ a (i+2) ≠ a i := by
  obtain ⟨⟨x,y⟩,hxy⟩ := he
  let B := {p : Row n × Row n // link s p.1 p.2}
  have ext (p : B) : ∃ z, link s p.val.2 z ∧ z ≠ p.val.1 := closed_link.mp hc _ _ p.property
  let step := fun p : B => (⟨(p.val.2,(ext p).choose),(ext p).choose_spec.1⟩ : B)
  let start : B := ⟨(.inl x,.inr y),trivial,hxy⟩
  let f := fun i : ℕ => Nat.rec (motive := fun _ => B) start (fun _ p => step p) i
  exact ⟨fun i => (f i).val.1,fun i => ⟨(f i).property,(ext (f i)).choose_spec.2⟩⟩

theorem repeat_gap (a : ℕ → Row n) :
    ∃ k : ℕ, 0 < k ∧ ∃ i, a (i+k) = a i := by
  have hn : ¬Function.Injective a := fun h => Infinite.not_finite (Finite.of_injective a h)
  rw [Function.Injective] at hn
  push Not at hn
  obtain ⟨i,j,hij,hn⟩ := hn
  rcases lt_or_gt_of_ne hn with ht|ht
  · exact ⟨j-i,by omega,i,by rw [show i+(j-i) = j by omega,hij]⟩
  · exact ⟨i-j,by omega,j,by rw [show j+(i-j) = i by omega,hij]⟩

theorem extract_word (hs : Circuit (transposePair n) s) :
    ∃ (k : ℕ) (_ : NeZero k), ∃ a : Fin k → Row n, RingWord a ∧ support a = s := by
  obtain ⟨z,hz⟩ := infinite_path hs.1 hs.2.1
  let d := Nat.find (repeat_gap z)
  obtain ⟨hd,i,hi⟩ := Nat.find_spec (repeat_gap z)
  change 0 < d at hd
  change z (i+d) = z i at hi
  have he : 2 < d := by
    have h₁ := cross_ne (hz i).1.1
    have h₂ := (hz i).2
    by_contra! hh
    rcases (by omega : d = 1 ∨ d = 2) with h|h
    · rw [h] at hi; exact h₁ hi.symm
    · rw [h] at hi; exact h₂ hi
  haveI : NeZero d := ⟨hd.ne'⟩
  let a : Fin d → Row n := fun j => z (i+j.val)
  have hj (x y : Fin d) (h : x.val < y.val) : a x ≠ a y := by
    intro hxy
    have hlt : d ≤ y.val-x.val := Nat.find_min' (repeat_gap z)
      ⟨by omega,i+x.val,by rw [show i+x.val+(y.val-x.val) = i+y.val by omega]; exact hxy.symm⟩
    omega
  have hin : Function.Injective a := by
    intro x y h
    rcases lt_trichotomy x.val y.val with ht|ht|ht
    · exact (hj x y ht h).elim
    · exact Fin.ext ht
    · exact (hj y x ht h.symm).elim
  have hw (j : Fin d) : a (j+1) = z (i+j.val+1) := by
    have hcast : (j.val:Fin d) = j := by ext; simp
    have ht : (j+1).val = (j.val+1)%d := by
      rw [← Fin.val_natCast, Nat.cast_add,Nat.cast_one,hcast]
    change z (i+(j+1).val) = _
    rw [ht,add_assoc i j.val]
    by_cases h : j.val+1 = d
    · simp [h,hi]
    rw [Nat.mod_eq_of_lt (by omega)]
  have hl (j : Fin d) : link s (a j) (a (j+1)) := by
    rw [hw]
    exact (hz _).1
  have ha : RingWord a := by
    refine ⟨hin,fun j => (hl j).1,?_⟩
    intro j h
    have h₀ : (1:Fin d)+1 = 0 := add_left_cancel
      (show j+(1+1) = j+0 by rw [← add_assoc,hin h,add_zero])
    have h₂ : (2:ℕ) % d = 0 := by
      have hcast : ((2:ℕ):Fin d) = 0 := by rw [show (2:ℕ) = 1+1 by rfl,Nat.cast_add,Nat.cast_one,h₀]
      exact congrArg Fin.val hcast
    rw [Nat.mod_eq_of_lt he] at h₂
    omega
  refine ⟨d,inferInstance,a,ha,hs.2.2 _ ?_ ha.closed ha.circuit.2.1⟩
  intro e he
  obtain ⟨j,_,rfl⟩ := mem_image.mp he
  exact (hl j).2

theorem from_circuit [NeZero k] (hs : Circuit (transposePair n) s) (hk : s.card = k) :
    ∃ a : Fin k → Row n, RingWord a ∧ support a = s := by
  obtain ⟨d,hd,a,ha,rfl⟩ := extract_word hs
  have he := ha.card.symm.trans hk
  subst d
  exact ⟨a,ha,rfl⟩

end Virial.RandomMatching.Inverse.Lift
