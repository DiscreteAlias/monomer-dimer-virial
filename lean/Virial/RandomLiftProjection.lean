import Virial.RandomLiftMarking
import Virial.RandomLiftOrientation

/-! Readings project to dart words without cancellation. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift.Ports
open Estimation Bass

variable {n r N D k : ℕ} [NeZero k] {F : Base r} {u v : Stub n r → Fin D}
  {B : Ports F N u v} {a : Fin k → F.graph.Dart} {z : Fin k → Fin N}
  {b : Fin k → Row n} {p : Pairing n r}

def present (B : Ports F N u v) (p : Pairing n r) (b : Fin k → Row n) :=
  ∀ i, p (B.L (markEdge b i)) = B.R (markEdge b i)

theorem port_neighbor (B : Ports F N u v) {x y w : Row n} (hy : cross x y) (hw : cross x w)
    (he : B.proj y = B.proj w)
    (h₁ : p (B.L (tag x y)) = B.R (tag x y))
    (h₂ : p (B.L (tag x w)) = B.R (tag x w)) : y = w := by
  cases x <;> cases y <;> cases w <;> simp only [cross] at hy hw <;> try contradiction
  · rename_i x y w
    have hl : B.L (tag (.inl x) (.inr y)) = B.L (tag (.inl x) (.inr w)) :=
      Prod.ext rfl (congrArg (B.port (.inl x)) he)
    rw [hl,h₂] at h₁
    exact congrArg Sum.inr (congrArg Prod.fst h₁.symm)
  · rename_i x y w
    have hr : B.R (tag (.inr x) (.inl y)) = B.R (tag (.inr x) (.inl w)) :=
      Prod.ext rfl (congrArg (B.port (.inr x)) he)
    rw [hr,← h₂] at h₁
    exact congrArg Sum.inl (congrArg Prod.fst (p.injective h₁))

theorem present_iff (B : Ports F N u v) (hp : ∀ x, v (p x) = u x) :
    b ∈ readings (pairGraph p) k ↔ B.legal b ∧ B.present p b := by
  constructor
  · intro he
    obtain ⟨hw,hb⟩ := (mem_filter.mp he).2
    have ht (i) := B.realizes (e := markEdge b i) hp (hb i)
    have hr : B.present p b := fun i => (ht i).2
    refine ⟨⟨hw.inj,?_,?_⟩,hr⟩
    · intro i
      have h := (ht i).1
      have hg := hw.flip i
      unfold markEdge at h
      cases e : b i <;> cases f : b (i+1) <;> simp only [e,f,tag,cross] at hg h <;>
        first | contradiction | exact h | exact h.symm
    · intro i h
      apply hw.skip i
      exact B.port_neighbor (hw.flip (i+1)) (cross_comm (hw.flip i)) h (hr (i+1))
        (by rw [tag_comm (hw.flip i)]; exact hr i)
  · rintro ⟨hb,hr⟩
    refine mem_filter.mpr ⟨mem_univ _,⟨hb.1,fun i => B.sides _ _ (hb.2.1 i),
      fun i h => hb.2.2 i (congrArg B.proj h)⟩,?_⟩
    intro i
    exact mem_pairGraph.mpr ⟨(B.L (markEdge b i)).2,congrArg Prod.fst (hr i)⟩


theorem project (hb : B.legal b) :
    ∃ a ∈ tours F.graph k, ∃ z ∈ B.good a, B.marked a z = b := by
  let a : Fin k → F.graph.Dart := fun i => ⟨(B.proj (b i),B.proj (b (i+1))),hb.2.1 i⟩
  let z := fun i => (B.chart (b i)).2
  have ht : a ∈ tours F.graph k := by
    refine mem_filter.mpr ⟨mem_univ _,fun i => ⟨rfl,?_⟩⟩
    intro h
    exact hb.2.2 i (congrArg (fun e : F.graph.Dart => e.snd) h.symm)
  have he : B.marked a z = b := by
    funext i
    exact B.chart.symm_apply_apply (b i)
  exact ⟨a,ht,z,mem_filter.mpr ⟨mem_univ _,he.symm ▸ hb.1⟩,he⟩

theorem mark_unique {a' : Fin k → F.graph.Dart} {z' : Fin k → Fin N}
    (ha : a ∈ tours F.graph k) (ha' : a' ∈ tours F.graph k)
    (h : B.marked a z = B.marked a' z') : a = a' ∧ z = z' := by
  have he (i) : (a i).fst = (a' i).fst := (Prod.mk.inj (B.chart.symm.injective (congrFun h i))).1
  constructor
  · funext i
    apply SimpleGraph.Dart.ext
    exact Prod.ext (he i) (((mem_filter.mp ha).2 i).1.trans
      ((he (i+1)).trans ((mem_filter.mp ha').2 i).1.symm))
  · exact funext fun i => congrArg Prod.snd (B.chart.symm.injective (congrFun h i))

theorem projected_count (B : Ports F N u v) (hp : ∀ x, v (p x) = u x) (k : ℕ) [NeZero k] :
    ((readings (pairGraph p) k).card:ℝ) =
      ∑ a ∈ tours F.graph k, ∑ z ∈ B.good a, if B.present p (B.marked a z) then (1:ℝ) else 0 := by
  let S := (tours F.graph k).sigma (fun a =>
    (B.good a).filter fun z => B.present p (B.marked a z))
  have hc : S.card = (readings (pairGraph p) k).card := by
    refine card_bij (fun t _ => B.marked t.1 t.2) ?_ ?_ ?_
    · rintro ⟨a,z⟩ h
      obtain ⟨ha,hz⟩ := mem_sigma.mp h
      obtain ⟨hz',hr⟩ := mem_filter.mp hz
      exact (B.present_iff hp).mpr ⟨legal_mark ha hz',hr⟩
    · rintro ⟨a,z⟩ h ⟨a',z'⟩ h' he
      obtain ⟨ha,hz⟩ := mark_unique (mem_sigma.mp h).1 (mem_sigma.mp h').1 he
      change a = a' at ha
      change z = z' at hz
      rw [ha,hz]
    · intro b hb
      obtain ⟨hl,hr⟩ := (B.present_iff hp).mp hb
      obtain ⟨a,ha,z,hz,he⟩ := project hl
      exact ⟨⟨a,z⟩,mem_sigma.mpr ⟨ha,mem_filter.mpr ⟨hz,by rw [he]; exact hr⟩⟩,he⟩
  rw [← hc]
  simp only [S,card_sigma,Nat.cast_sum,sum_boole]

end Virial.RandomMatching.Inverse.Lift.Ports
