import Virial.Projection

/-! Root the six-dimensional lift at an arbitrary oriented edge. The
change of frame includes the phase change when a half is exchanged. -/
namespace Virial.Certificate
open Crystal FirstReturn

namespace Frame

abbrev Label := Color 3
def phase (z : State) (e : Bool) (s : State) : State :=
  let b := s.1 != z.1
  let k := if z.1 then z.2 - s.2 else s.2 - z.2
  (b, if e then (if b then 1 else 0) - k else k)

def recolor (z : State) (e : Bool) (t : Fin 3) (i : Label) : Label :=
  let r := if z.1 then (if i.1 then 0 else 1) - i.2 else i.2
  (i.1 != e, (if e then -r else r) + t)

def cost (s : State) (i : Label) :=
  signed s.1 (fh (if s.1 then Hex.phase true s.2 i else s.2) i)

def edge (z : State) (e : Bool) (t k : Fin 3) (i : Label) :=
  cost (phase z e (false,k)) (recolor z e t i)

def avg (z : State) (e : Bool) (t : Fin 3) (i : Label) :=
  (edge z e t 0 i + edge z e t 1 i + edge z e t 2 i) / 3

def third (z : State) (e : Bool) (t k : Fin 3) :=
  edge z e t k (false,0) - avg z e t (false,0)

def linear (z : State) (e : Bool) (t : Fin 3) (x : Hex.Triple) :=
  avg z e t (false,0) * x.1.1 + avg z e t (false,1) * x.1.2 +
  avg z e t (true,0) * x.2.1.1 + avg z e t (true,1) * x.2.1.2 +
  third z e t 0 * x.2.2.1 + third z e t 1 * x.2.2.2

theorem linear_add (z : State) (e : Bool) (t : Fin 3) (x y : Hex.Triple) :
    linear z e t (x+y) = linear z e t x + linear z e t y := by
  simp only [linear, Prod.fst_add, Prod.snd_add, mul_add]
  abel

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

theorem start_ok : ∀ (z : State) (e : Bool), phase z e z = start := by
  simp only [Prod.forall]
  decide +kernel

theorem target_ok : ∀ (z : State) (i j : Label),
    recolor z (i.1 != j.1) (j.2 - (recolor z (i.1 != j.1) 0 i).2) i = j := by
  simp only [Prod.forall]
  decide +kernel

theorem colors_ok : ∀ (z : State) (e : Bool) (t : Fin 3) (i j : Label),
    (recolor z e t i = recolor z e t j → i = j) ∧
    ((recolor z e t i).1 = (recolor z e t j).1 ↔ i.1 = j.1) := by
  simp only [Prod.forall]
  decide +kernel

theorem step_ok : ∀ (z : State) (e : Bool) (t : Fin 3) (b : Bool) (k : Fin 3) (i : Label),
    phase z e (!b, Hex.phase b k i) = lift.next (phase z e (b,k)) (recolor z e t i) ∧
    signed b (linear z e t (Hex.jump (if b then Hex.phase true k i else k) i)) =
      cost (phase z e (b,k)) (recolor z e t i) := by
  simp only [Prod.forall]
  decide +kernel

theorem scalar_step (z : State) (e : Bool) (t : Fin 3) (x : Hex.Index) (b : Bool) (i : Label) :
    linear z e t (Hex.center (Hex.wiring.step b i x) (!b)) = linear z e t (Hex.center x b) +
      cost (phase z e (b,x.1)) (recolor z e t i) := by
  rw [← (step_ok z e t b x.1 i).2]
  cases b
  · exact (congrArg (linear z e t) (Hex.jump_eq x i)).trans (linear_add _ _ _ _ _)
  have hh := Hex.jump_eq (Hex.wiring.step true i x) i
  rw [show Hex.wiring.step false i (Hex.wiring.step true i x) = x from
    Hex.wiring.back true i x] at hh
  have h := congrArg (linear z e t) hh
  rw [linear_add] at h
  change _ = _ + -linear z e t (Hex.jump (Hex.wiring.step true i x).1 i)
  rw [h, add_neg_cancel_right]
  <;> rfl

end Frame

open Frame in
theorem lift_map : Covers Hex.wiring lift := by
  intro z a d
  let y : State := (z.2, z.1.1)
  let e := a.1 != d.1
  let t := d.2 - (recolor y e 0 a).2
  have hi : Function.Injective (recolor y e t) := fun i j => (colors_ok y e t i j).1
  let σ := Equiv.ofBijective (recolor y e t) (Fintype.bijective_iff_injective_and_card.mpr ⟨hi,rfl⟩)
  refine project Hex.wiring lift cost (fun _ _ => rfl) z a d σ (target_ok y a d)
    (fun i j => (colors_ok y e t i j).2)
    (fun x => phase y e (x.2, x.1.1)) (fun x => linear y e t (Hex.center x.1 x.2))
    (start_ok y e) ?_ ?_
  · exact fun x i => (step_ok y e t x.2 x.1.1 i).1
  exact fun x i => scalar_step y e t x.1 x.2 i

end Virial.Certificate
