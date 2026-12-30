import Virial.RandomConnectedDefects
import Virial.RandomConnectedPorts
import Virial.RandomConnectedCover

/-!
# Fresh returns in a deterministic physical traversal
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

open Search
variable {n k t : ℕ} {p : Pairing n 3} {a : Prescription n 3} {A : ℝ}

def marked (a : Prescription n 3) (b : Bool) : EdgeSet n 3 :=
  usedRows (known (!b) a) ×ˢ univ

def feeHit (a : Prescription n 3) (x : Port n) (y : Stub n 3) :=
  if x.2 ∉ known x.1 a ∧ y ∈ marked a x.1 then 1 else (0:ℕ)

def advance (x : Port n) (y : Stub n 3) (c : Bool) : Port n :=
  turn (!x.1,y) c

def record (a : Prescription n 3) (x : Port n) (y : Stub n 3) :=
  if x.2 ∈ known x.1 a then a else extend x.1 x.2 y a

def endList (p : Pairing n 3) : Prescription n 3 → Port n → List Bool → Prescription n 3
  | a, _, [] => a
  | a, x, c::l =>
    let y := look x.1 p x.2
    endList p (record a x y) (advance x y c) l

def hits (p : Pairing n 3) : Prescription n 3 → Port n → List Bool → ℕ
  | _, _, [] => 0
  | a, x, c::l =>
    let y := look x.1 p x.2
    feeHit a x y + hits p (record a x y) (advance x y c) l

theorem end_fits (hp : Fits a p) (x : Port n) (l : List Bool) :
    Fits (endList p a x l) p := by
  induction l generalizing x a with
  | nil => exact hp
  | cons c l ih =>
    rw [endList]
    dsimp only
    apply ih
    unfold record
    split
    · exact hp
    exact (extend_fits ..).mpr ⟨rfl,hp⟩

theorem hits_length (p : Pairing n 3) (a : Prescription n 3) (x : Port n) (l : List Bool) :
    hits p a x l ≤ l.length := by
  induction l generalizing x a with
  | nil => exact le_rfl
  | cons c l ih =>
    rw [hits,List.length_cons]
    dsimp only
    let y := look x.1 p x.2
    have hh := ih (record a x y) (advance x y c)
    unfold y at hh
    unfold feeHit
    split <;> omega

theorem known_card (b : Bool) (a : Prescription n 3) :
    (known b a).card ≤ a.length := by
  unfold known
  exact List.toFinset_card_le.trans_eq (List.length_map ..)

theorem marked_card (b : Bool) (a : Prescription n 3) :
    (marked a b).card ≤ 3*a.length := by
  rw [marked,card_product,card_univ,Fintype.card_fin,mul_comm]
  exact Nat.mul_le_mul_right _ (card_image_le.trans (known_card _ _))

theorem exposed_eq {q : Pairing n 3} {b : Bool} {x : Stub n 3}
    (hx : x ∈ known b a) (hp : Fits a p) (hq : Fits a q) :
    look b p x = look b q x := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  cases b
  · exact (hp e he).trans (hq e he).symm
  change p.symm e.2 = q.symm e.2
  exact (show p.symm e.2 = e.1 by rw [← hp e he,p.symm_apply_apply]).trans
    (by rw [← hq e he,q.symm_apply_apply])

end Window
end Virial.RandomMatching.Connected
