import Virial.RandomLiftExtract

/-! Exactly two orientations and one choice of root per edge. -/
noncomputable section
open Finset
open scoped Classical Fin.NatCast
namespace Virial.RandomMatching.Inverse.Lift
open Inventory

variable {n k : ℕ} [NeZero k] {a b : Fin k → Row n} {x y : Row n}

theorem rooted_unique (ha : RingWord a) (hb : RingWord b) (hs : support a = support b)
    (h₀ : a 0 = b 0) (h₁ : a 1 = b 1) : a = b := by
  have he (j : ℕ) : a j = b j ∧ a ((j:Fin k)+1) = b ((j:Fin k)+1) := by
    induction j with
    | zero => simpa using And.intro h₀ h₁
    | succ j ih =>
      rw [Nat.cast_succ]
      refine ⟨ih.2,?_⟩
      apply hb.extension j
      · rw [← hs,← ih.2]
        exact ha.edge _
      · rw [← ih.1]
        exact ha.skip _
  funext i
  simpa using (he i.val).1

theorem RingWord.shift (ha : RingWord a) (j : Fin k) :
    RingWord (fun i => a (j+i)) ∧ support (fun i => a (j+i)) = support a := by
  have hb : RingWord (fun i => a (j+i)) := by
    refine ⟨fun _ _ h => add_left_cancel (ha.inj h),?_,?_⟩
    · intro i; simpa only [← add_assoc] using ha.flip (j+i)
    · intro i; simpa only [← add_assoc] using ha.skip (j+i)
  refine ⟨hb,eq_of_subset_of_card_le ?_ (by rw [hb.card,ha.card])⟩
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  simpa only [← add_assoc] using (ha.edge (j+i)).2

theorem RingWord.backward (ha : RingWord a) (j : Fin k) :
    RingWord (fun i => a (j-i)) ∧ support (fun i => a (j-i)) = support a := by
  have hb : RingWord (fun i => a (j-i)) := by
    refine ⟨fun _ _ h => sub_right_inj.mp (ha.inj h),?_,?_⟩
    · intro i
      rw [← sub_sub]
      exact (ha.prev _).1
    · intro i
      have hh := (ha.skip (j-(i+1+1))).symm
      rw [show j-(i+1+1)+1+1 = j-i by abel] at hh
      exact hh
  refine ⟨hb,eq_of_subset_of_card_le ?_ (by rw [hb.card,ha.card])⟩
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  dsimp only
  rw [← sub_sub]
  exact (ha.prev _).2

theorem RingWord.rooted (ha : RingWord a) (hx : link (support a) x y) :
    ∃ b : Fin k → Row n, RingWord b ∧ support b = support a ∧ b 0 = x ∧ b 1 = y := by
  obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := ha.directed hx
  · exact ⟨_,(ha.shift i).1,(ha.shift i).2,by simp,rfl⟩
  · exact ⟨_,(ha.backward (i+1)).1,(ha.backward (i+1)).2,by simp,by simp⟩

def ringWords (s : Edges n) (k : ℕ) [NeZero k] :=
  univ.filter fun a : Fin k → Row n => RingWord a ∧ support a = s

theorem rooted_count (s : Edges n) (hs : Circuit (transposePair n) s) (hk : s.card = k) :
    (ringWords s k).card = 2*k := by
  let g : Edge n × Bool → Row n × Row n := fun p =>
    if p.2 then (.inl p.1.1,.inr p.1.2) else (.inr p.1.2,.inl p.1.1)
  have hi : Function.Injective g := by
    rintro ⟨⟨x,y⟩,a⟩ ⟨⟨w,z⟩,b⟩ h
    cases a <;> cases b <;> simp [g] at h ⊢ <;> tauto
  let E := (s ×ˢ (univ : Finset Bool)).image g
  have hm (x y : Row n) : (x,y) ∈ E ↔ link s x y := by
    constructor
    · intro h
      obtain ⟨⟨⟨u,v⟩,b⟩,ht,he⟩ := mem_image.mp h
      have hv := (mem_product.mp ht).1
      cases b <;> simp [g] at he <;> obtain ⟨rfl,rfl⟩ := he <;> exact ⟨trivial,hv⟩
    · rintro ⟨hx,he⟩
      cases x <;> cases y
      · exact False.elim hx
      · exact mem_image.mpr ⟨(_,true),mem_product.mpr ⟨he,mem_univ _⟩,rfl⟩
      · exact mem_image.mpr ⟨(_,false),mem_product.mpr ⟨he,mem_univ _⟩,rfl⟩
      · exact False.elim hx
  have hcard : E.card = 2*k := by
    simp [E,card_image_of_injective _ hi,hk,Nat.mul_comm]
  rw [← hcard]
  refine card_bij (fun a _ => (a 0,a 1)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨hh,rfl⟩ := (mem_filter.mp ha).2
    exact (hm _ _).mpr (by simpa using hh.edge 0)
  · intro a ha b hb he
    obtain ⟨h₁,e₁⟩ := (mem_filter.mp ha).2
    obtain ⟨h₂,e₂⟩ := (mem_filter.mp hb).2
    exact rooted_unique h₁ h₂ (e₁.trans e₂.symm) (congrArg Prod.fst he) (congrArg Prod.snd he)
  · rintro ⟨x,y⟩ h
    obtain ⟨a,ha,rfl⟩ := from_circuit hs hk
    obtain ⟨b,hb,he,hx,hy⟩ := ha.rooted ((hm x y).mp h)
    exact ⟨b,mem_filter.mpr ⟨mem_univ _,hb,he⟩,Prod.ext hx hy⟩


def readings (A : Adj n) (k : ℕ) [NeZero k] :=
  univ.filter fun a : Fin k → Row n =>
    RingWord a ∧ ∀ i, (tag (a i) (a (i+1))).2 ∈ A (tag (a i) (a (i+1))).1

theorem reading_count {r : ℕ} (p : Pairing n r) (hs : SimplePair p) :
    ((readings (pairGraph p) k).card:ℝ) = 2 * k * circuitCount p k := by
  let A := pairGraph p
  have hu : readings A k = (graphCycles A k).biUnion (fun s => ringWords s k) := by
    ext a
    simp only [readings,mem_biUnion,mem_filter,mem_univ,true_and,ringWords]
    constructor
    · rintro ⟨ha,hb⟩
      refine ⟨support a,mem_graphCycles.mpr ⟨⟨ha.card,ha.circuit⟩,?_⟩,ha,rfl⟩
      intro e he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact hb i
    · rintro ⟨_,he,ha,rfl⟩
      exact ⟨ha,fun i => (mem_graphCycles.mp he).2 _ (ha.edge i).2⟩
  have hd : Set.PairwiseDisjoint (↑(graphCycles A k) : Set (EdgeSet n n)) (fun s => ringWords s k) := by
    intro s _ t _ hn
    exact disjoint_left.mpr fun _ hs ht => hn ((mem_filter.mp hs).2.2.symm.trans (mem_filter.mp ht).2.2)
  have hc (s) (he : s ∈ graphCycles A k) : (ringWords s k).card = 2*k :=
    rooted_count s (mem_graphCycles.mp he).1.2 (mem_graphCycles.mp he).1.1
  rw [show pairGraph p = A from rfl,hu,card_biUnion hd,sum_congr rfl hc,sum_const,
    smul_eq_mul,show A = pairGraph p from rfl,graphCycles_card hs,circuitCount]
  push_cast
  ring


end Virial.RandomMatching.Inverse.Lift
