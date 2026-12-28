import Virial.RandomLiftUniform
import Virial.RandomLiftLink
import Virial.RandomBassGraph

/-! A lift specified locally. Each sheet has exactly one port towards
each neighbouring base vertex. A type is an unoriented base edge. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation Bass

variable {n r N D : ℕ} {F : Base r} {u v : Stub n r → Fin D}

structure Ports (F : Base r) (N : ℕ) (u v : Stub n r → Fin D) where
  chart : Row n ≃ Fin F.order × Fin N
  port : Row n → Fin F.order → Fin r
  sides : ∀ x y, F.graph.Adj (chart x).1 (chart y).1 → cross x y
  injective : ∀ x y z, F.graph.Adj (chart x).1 y → F.graph.Adj (chart x).1 z →
    port x y = port x z → y = z
  label : ∀ i j a b, u (i,a) = v (j,b) ↔
    F.graph.Adj (chart (.inl i)).1 (chart (.inr j)).1 ∧
    a = port (.inl i) (chart (.inr j)).1 ∧ b = port (.inr j) (chart (.inl i)).1

namespace Ports
variable (B : Ports F N u v)

def proj (x : Row n) := (B.chart x).1
def L (e : Edge n) := (e.1, B.port (.inl e.1) (B.proj (.inr e.2)))
def R (e : Edge n) := (e.2, B.port (.inr e.2) (B.proj (.inl e.1)))

include B in
theorem separated : Separated u v := by
  intro x y i j a b h₁ h₂
  exact ((B.label _ _ _ _).mp h₁).2.1.trans ((B.label _ _ _ _).mp h₂).2.1.symm

theorem compatible {x y : Row n} (h : F.graph.Adj (B.proj x) (B.proj y)) :
    u (B.L (tag x y)) = v (B.R (tag x y)) := by
  have hc := B.sides x y h
  cases x <;> cases y
  · exact False.elim hc
  · exact (B.label _ _ _ _).mpr ⟨h,rfl,rfl⟩
  · exact (B.label _ _ _ _).mpr ⟨h.symm,rfl,rfl⟩
  · exact False.elim hc

theorem realizes {p : Pairing n r} (hp : ∀ x, v (p x) = u x) {e : Edge n}
    (he : e.2 ∈ pairGraph p e.1) :
    F.graph.Adj (B.proj (.inl e.1)) (B.proj (.inr e.2)) ∧ p (B.L e) = B.R e := by
  obtain ⟨i,j⟩ := e
  obtain ⟨a,ha⟩ := mem_pairGraph.mp he
  change (p (i,a)).1 = j at ha
  subst j
  obtain ⟨hg,h₁,h₂⟩ := (B.label i _ a _).mp (hp (i,a)).symm
  refine ⟨hg,?_⟩
  have hl : B.L (i,(p (i,a)).1) = (i,a) := Prod.ext rfl h₁.symm
  rw [hl]
  exact Prod.ext rfl h₂

end Ports
end Virial.RandomMatching.Inverse.Lift
