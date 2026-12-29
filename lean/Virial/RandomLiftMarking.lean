import Virial.RandomLiftPorts
import Virial.RandomLiftWalks

/-! Nonbacktracking projected words have no repeated requests at
a port whenever their lifted vertices are distinct. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift.Ports
open Estimation Bass

variable {n r N D k : ℕ} [NeZero k] {F : Base r} {u v : Stub n r → Fin D}
  (B : Ports F N u v)

def marked (a : Fin k → F.graph.Dart) (z : Fin k → Fin N) : Fin k → Row n :=
  fun i => B.chart.symm ((a i).fst,z i)

theorem proj_mark (a : Fin k → F.graph.Dart) (z : Fin k → Fin N) (i : Fin k) :
    B.proj (B.marked a z i) = (a i).fst := by simp [marked,proj]

def legal (b : Fin k → Row n) :=
  Function.Injective b ∧ (∀ i, F.graph.Adj (B.proj (b i)) (B.proj (b (i+1)))) ∧
    ∀ i, B.proj (b (i+1+1)) ≠ B.proj (b i)

def good (a : Fin k → F.graph.Dart) :=
  univ.filter fun z : Fin k → Fin N => Function.Injective (B.marked a z)

theorem distinct (a : Fin k → F.graph.Dart) (z : Fin k → Fin N)
    (hz : Function.Injective z) : z ∈ B.good a := by
  refine mem_filter.mpr ⟨mem_univ _,fun i j he => hz ?_⟩
  exact congrArg Prod.snd (B.chart.symm.injective he)

variable {B} {a : Fin k → F.graph.Dart} {z : Fin k → Fin N} {b : Fin k → Row n}

theorem legal_mark (ha : a ∈ tours F.graph k) (hz : z ∈ B.good a) :
    B.legal (B.marked a z) := by
  have he := (mem_filter.mp ha).2
  refine ⟨(mem_filter.mp hz).2,?_,?_⟩
  · intro i
    rw [proj_mark,proj_mark,← (he i).1]
    exact (a i).adj
  · intro i
    rw [proj_mark,proj_mark]
    intro hh
    exact (he i).2 (SimpleGraph.Dart.ext _ _ (Prod.ext (he i).1 (hh.symm.trans (he (i+1)).1.symm)))

def around (b : Fin k → Row n) (i : Fin k) (x y : Row n) :=
  (b i = x ∧ b (i+1) = y) ∨ (b i = y ∧ b (i+1) = x)

theorem around.left {i : Fin k} {x y : Row n} (h : around b i x y) : around b i y x :=
  Or.symm h

theorem around.adj (hb : B.legal b) {i : Fin k} {x y : Row n} (h : around b i x y) :
    F.graph.Adj (B.proj x) (B.proj y) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hb.2.1 _
  · exact (hb.2.1 _).symm

theorem port_unique (hb : B.legal b) {i j : Fin k} {x y w : Row n}
    (hi : around b i x y) (hj : around b j x w)
    (he : B.port x (B.proj y) = B.port x (B.proj w)) : i = j := by
  have hh := B.injective _ _ _ (hi.adj hb) (hj.adj hb) he
  rcases hi with ⟨hx,hy⟩|⟨hy,hx⟩ <;> rcases hj with ⟨ha,hw⟩|⟨hw,ha⟩
  · exact hb.1 (hx.trans ha.symm)
  · have h := hb.1 (hx.trans ha.symm)
    exact (hb.2.2 j (by rw [← h,hy,hw]; exact hh)).elim
  · have h := hb.1 (hx.trans ha.symm)
    exact (hb.2.2 i (by rw [h,hw,hy]; exact hh.symm)).elim
  · exact add_right_cancel (hb.1 (hx.trans ha.symm))

def markEdge (b : Fin k → Row n) (i : Fin k) := tag (b i) (b (i+1))

theorem mark_incident (hb : B.legal b) (i : Fin k) :
    around b i (.inl (markEdge b i).1) (.inr (markEdge b i).2) := by
  have hh := B.sides _ _ (hb.2.1 i)
  unfold around markEdge
  cases h : b i <;> cases h' : b (i+1) <;> simp_all [cross,tag]

theorem left_inj (hb : B.legal b) : Function.Injective (fun i => B.L (markEdge b i)) := by
  intro i j he
  have hx : (markEdge b i).1 = (markEdge b j).1 := by exact congrArg (fun x : Stub n r => x.1) he
  have hi := mark_incident hb i
  have ht := congrArg Prod.snd he
  change B.port (.inl (markEdge b i).1) _ = B.port (.inl (markEdge b j).1) _ at ht
  rw [hx] at hi ht
  exact port_unique hb hi (mark_incident hb j) ht

theorem right_inj (hb : B.legal b) : Function.Injective (fun i => B.R (markEdge b i)) := by
  intro i j he
  have hx : (markEdge b i).2 = (markEdge b j).2 := congrArg Prod.fst he
  have hi := (mark_incident hb i).left
  have ht := congrArg Prod.snd he
  change B.port (.inr (markEdge b i).2) _ = B.port (.inr (markEdge b j).2) _ at ht
  rw [hx] at hi ht
  exact port_unique hb hi (mark_incident hb j).left ht

end Virial.RandomMatching.Inverse.Lift.Ports
