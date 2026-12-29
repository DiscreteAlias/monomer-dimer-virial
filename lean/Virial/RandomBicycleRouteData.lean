import Virial.RandomBicycleReweight

/-! Check the reciprocal cycle factors by a finite list of actual
cycles. The two paths may have equal lengths. The cycles still have
to be counted separately. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Explore

abbrev Lengths := (ℕ × ℕ) × (ℕ × ℕ)
def lengths (t : ℕ) : Finset Lengths :=
  let L := range (t+1) ×ˢ range (t+1)
  L ×ˢ L

variable {n : ℕ} {p : Pairing n 9} {s : EdgeSet n 9} {B : ℝ}

def Traces (p : Pairing n 9) (s : EdgeSet n 9) (h : ℕ) (F : Completion rate B)
    (u : ℕ × ℕ) : Prop :=
  s.card = h + u.1 + u.2 ∧
  ∃ x y : EdgeSet n 9, x ≠ y ∧
    x.card = F.routes.x.length u.1 u.2 ∧ y.card = F.routes.y.length u.1 u.2 ∧
    if F.includeThird then
      ∃ z : EdgeSet n 9, z ≠ x ∧ z ≠ y ∧ z.card = F.routes.z.length u.1 u.2 ∧
        inside p s = {z,x,y}
    else inside p s = {x,y}

theorem trace_weight {h : ℕ} {F : Completion rate B} {u : ℕ × ℕ}
    (hs : Traces p s h F u) (t : ℕ) :
    weight t p s = blockWeight t h F.routes F.includeThird u.1 u.2 := by
  obtain ⟨he,x,y,hxy,hx,hy,hf⟩ := hs
  unfold weight blockWeight cycleBlock
  rw [he,← hx,← hy]
  split at hf
  next hh =>
    obtain ⟨z,hzx,hzy,hz,hc⟩ := hf
    rw [hc,prod_insert (by simp [hzx,hzy]),prod_insert (by simp [hxy]),prod_singleton,
      if_pos hh,← hz]
    congr 1
    ring
  next hh =>
    rw [hf,prod_insert (by simp [hxy]),prod_singleton,if_neg hh]
    congr 1
    ring

def cyclesAt (F G : Completion rate B) (t h : ℕ) (l : Lengths) :=
  blockWeight t h F.routes F.includeThird l.1.1 l.1.2 *
    blockWeight t h G.routes G.includeThird l.2.1 l.2.2

def turns (K L U V : ℕ → ℝ) (l : Lengths) := (K l.1.1 * L l.1.2) * (U l.2.1 * V l.2.2)

theorem sum_turns (F G : Completion rate B) (K L U V : ℕ → ℝ) (t h : ℕ) :
    ∑ l ∈ lengths t, turns K L U V l * cyclesAt F G t h l =
      byLengths F K L t h * byLengths G U V t h := by
  simp only [lengths,sum_product,turns,cyclesAt,byLengths,sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

end Virial.RandomMatching.Bicycle.Explore
