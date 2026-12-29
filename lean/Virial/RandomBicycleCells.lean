import Virial.RandomBicycleCoreBound
import Virial.RandomBicycleRouteData
import Virial.RandomBicycleGrouping

/-! A combinatorial sufficient condition indexed by the actual common
restriction, an integer attachment code and four free lengths. The
remaining identities are unsigned at each index. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Explore
open Inverse.Lift Inverse.Estimation Inverse.Bass

variable {n N M t : ℕ} {F : Base 9} {B : ℝ}

def code (tag : Joint n → ℕ) (a : Joint n) : Mark n := (core a,tag a)
def height (a : Joint n) := (a.1.1 ∩ a.1.2).card

def cells (n t h : ℕ) (tag : Joint n → ℕ) (i : Mark n) :=
  ((twoTable t critical).filter fun a : Joint n => height a = h).filter fun a => code tag a = i

def corrected (C : Chart F n N) (a : Joint n) :=
  correction C a * bothMass N C.source C.target a

structure Routing (C : Chart F n N) (t M : ℕ) (B : ℝ) where
  G : Grouping (Mark n) rate B
  H : Paths G
  tag : Joint n → ℕ
  lens : Joint n → Lengths
  sizes : ∀ h ∈ G.sizes, 1 ≤ h
  tagged : ∀ h ∈ G.sizes, ∀ i ∈ G.marks h, i.1 ∈ cores n h ∧ i.2 < M*h^4
  weight : ∀ h ∈ G.sizes, ∀ i ∈ G.marks h, G.w h i = baseMass N C.source C.target i.1
  present : ∀ a ∈ twoTable t critical,
    height a ∈ G.sizes ∧ code tag a ∈ G.marks (height a) ∧ lens a ∈ lengths t
  cycles : ∀ h ∈ G.sizes, ∀ i ∈ G.marks h, ∀ a ∈ cells n t h tag i,
    Traces a.2 a.1.1 h (G.first h i) (lens a).1 ∧
    Traces a.2 a.1.2 h (G.second h i) (lens a).2
  unsigned : ∀ h ∈ G.sizes, ∀ i ∈ G.marks h, ∀ l ∈ lengths t,
    ∑ a ∈ (cells n t h tag i).filter (fun a => lens a = l), corrected C a =
      G.w h i * turns (H.K h i) (H.L h i) (H.U h i) (H.V h i) l / (N:ℝ)^2

variable {C : Chart F n N}

theorem Routing.cell_sum (R : Routing C t M B) {h : ℕ} (hh : h ∈ R.G.sizes)
    {i : Mark n} (hi : i ∈ R.G.marks h) :
    ∑ a ∈ cells n t h R.tag i, corrected C a * jointValue t a =
      R.G.w h i *
        (byLengths (R.G.first h i) (R.H.K h i) (R.H.L h i) t h *
         byLengths (R.G.second h i) (R.H.U h i) (R.H.V h i) t h) / (N:ℝ)^2 := by
  have hl (a : Joint n) (ha : a ∈ cells n t h R.tag i) : R.lens a ∈ lengths t :=
    (R.present a (mem_filter.mp (mem_filter.mp ha).1).1).2.2
  rw [collect R.lens _ _ _ hl,← sum_turns,mul_sum,sum_div]
  refine sum_congr rfl fun l hl' => ?_
  let v := cyclesAt (R.G.first h i) (R.G.second h i) t h l
  calc
    _ = ∑ a ∈ (cells n t h R.tag i).filter (fun a => R.lens a = l), corrected C a * v := by
      refine sum_congr rfl fun a ha => ?_
      obtain ⟨ha,he⟩ := mem_filter.mp ha
      obtain ⟨h1,h2⟩ := R.cycles h hh i hi a ha
      unfold v
      rw [jointValue,trace_weight h1,trace_weight h2,he,cyclesAt]
    _ = _ := by
      rw [← sum_mul,R.unsigned h hh i hi l hl']
      unfold v
      ring

theorem Routing.identity (R : Routing C t M B) :
    idealCritical C t = R.H.sum t N := by
  have he : idealCritical C t = ∑ a ∈ twoTable t critical, corrected C a * jointValue t a :=
    sum_congr rfl fun a _ => (mul_assoc _ _ _).symm
  rw [he,collect height R.G.sizes _ _ (fun a ha => (R.present a ha).1),Paths.sum,sum_div]
  refine sum_congr rfl fun h hh => ?_
  have hi (a : Joint n) (ha : a ∈ (twoTable t critical).filter (fun a => height a = h)) :
      code R.tag a ∈ R.G.marks h := by
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    rw [← he]
    exact (R.present a ha).2.1
  rw [collect (code R.tag) _ _ _ hi,sum_div]
  exact sum_congr rfl fun _ h' => R.cell_sum hh h'

end Virial.RandomMatching.Bicycle.Explore
