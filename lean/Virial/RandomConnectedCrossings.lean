import Virial.RandomConnectedLandings
import Virial.RandomConnectedScripts

/-!
# The fresh-edge excess over new vertices equals the number of actual returns
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

open Search
variable {n k t : ℕ} {p : Pairing n 3} {a : Prescription n 3} {A : ℝ}

def rowsOn (p : Pairing n 3) (U : EdgeSet n 3) :=
  (usedRows U).card + (usedRows (U.image p)).card

def pieces (p : Pairing n 3) (U T : EdgeSet n 3) :=
  (U ∪ T).card + rowsOn p U - (U.card + rowsOn p (U ∪ T))

theorem rows_eq (ha : Fits a p) : vertices a = rowsOn p (known false a) := by
  rw [vertices,pop,pop,known_right ha,rowsOn]

theorem trace_balance (ha : Fits a p) {x : Port n} (ho : occupied a x) (l : List Bool) :
    (known false (endList p a x l)).card + vertices a =
      (known false a).card + vertices (endList p a x l) + hits p a x l := by
  induction l generalizing a x with
  | nil => simp [endList,hits]
  | cons c l ih =>
    rw [endList,hits]
    have he := ih (record_fits ha x) (next_occupied ha x c)
    have hd := discover ha ho
    dsimp only at hd
    omega

theorem hits_eq (ha : Fits a p) {x : Port n} (ho : occupied a x) (l : List Bool) :
    pieces p (known false a) (trail p x l) = hits p a x l := by
  have he := trace_balance ha ho l
  rw [rows_eq ha,rows_eq (end_fits ha x l),trail_sub ha] at he
  unfold pieces
  omega

def several (U : EdgeSet n 3) (j t : ℕ) (p : Pairing n 3) :=
  (meets U j p).filter fun s => t ≤ pieces p U s

theorem several_read (ha : Fits a p) (j t : ℕ) :
    displays (tested (known false a) j) p a t (several (known false a) j t p) := by
  intro s hs
  obtain ⟨hs,hf⟩ := mem_filter.mp hs
  obtain ⟨i,hi,he⟩ := all_read hs
  refine ⟨i,hi,he,?_⟩
  have ho : occupied a i.1 := by
    obtain ⟨⟨x,l⟩,hx,rfl⟩ := mem_image.mp hi
    exact mem_image_of_mem Prod.fst (mem_product.mp hx).1
  rw [← hits_eq ha ho,he]
  exact hf

end Window
end Virial.RandomMatching.Connected
