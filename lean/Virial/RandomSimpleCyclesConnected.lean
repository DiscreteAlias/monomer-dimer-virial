import Virial.RandomSimpleCycles

/-!
# Graph cycles as connected two-regular edge sets

Two edges are adjacent when they have a left or a right endpoint in common.
The reachability relation takes steps only along the chosen edges, so it
allows chords and other unused ambient edges. This gives the usual
connected two-regular characterization of undirected simple cycles.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inventory

variable {n d : ℕ} {s t : EdgeSet n n} {A : Adj n}

def edgeStep (s : EdgeSet n n) (a b : Fin n × Fin n) : Prop :=
  b ∈ s ∧ (a.1 = b.1 ∨ a.2 = b.2)

def edgeConnected (s : EdgeSet n n) : Prop :=
  s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, Relation.ReflTransGen (edgeStep s) a b

def twiceOn (f : Fin n × Fin n → Fin n) (s : EdgeSet n n) : Prop :=
  ∀ i, (s.filter (fun e => f e = i)).card = 0 ∨ (s.filter (fun e => f e = i)).card = 2

def twoRegular (s : EdgeSet n n) : Prop :=
  twiceOn Prod.fst s ∧ twiceOn Prod.snd s

private theorem twoRegular_iff :
    twoRegular s ↔ DoubleRows s ∧ DoubleRows (s.image (transposePair n)) := by
  have h (i : Fin n) :
      ((s.image (transposePair n)).filter (fun e => e.1 = i)).card =
        (s.filter (fun e => e.2 = i)).card := by
    rw [filter_image, card_image_of_injective _ (transposePair n).injective] <;> rfl
  simp only [twoRegular, twiceOn, DoubleRows, h]

private theorem closedRows_iff :
    ClosedRows (transposePair n) s ↔
      (∀ i, (s.filter (fun e => e.1 = i)).card ≠ 1) ∧
      (∀ i, (s.filter (fun e => e.2 = i)).card ≠ 1) := by
  have h (i : Fin n) :
      ((s.image (transposePair n)).filter (fun e => e.1 = i)).card =
        (s.filter (fun e => e.2 = i)).card := by
    rw [filter_image, card_image_of_injective _ (transposePair n).injective] <;> rfl
  simp only [ClosedRows, Eligible, h]

private theorem closed_on_component (f : Fin n × Fin n → Fin n) (ht : t ⊆ s)
    (hs : ∀ i, (s.filter (fun e => f e = i)).card ≠ 1)
    (hc : ∀ a ∈ t, ∀ b ∈ s, f a = f b → b ∈ t) :
    ∀ i, (t.filter (fun e => f e = i)).card ≠ 1 := by
  intro i hi
  obtain ⟨a,ha⟩ := card_pos.mp (hi.symm ▸ (by decide : (0:ℕ) < 1) :
    0 < (t.filter (fun e => f e = i)).card)
  obtain ⟨hat,hai⟩ := mem_filter.mp ha
  have he : s.filter (fun e => f e = i) = t.filter (fun e => f e = i) := by
    ext b
    simp only [mem_filter]
    exact ⟨fun hb => ⟨hc a hat b hb.1 (hai.trans hb.2.symm),hb.2⟩,
      fun hb => ⟨ht hb.1,hb.2⟩⟩
  exact hs i (by rw [he,hi])

private theorem connected_of_circuit (hs : Circuit (transposePair n) s) :
    edgeConnected s := by
  refine ⟨hs.2.1,?_⟩
  intro a ha b hb
  let T := s.filter (fun x => Relation.ReflTransGen (edgeStep s) a x)
  have ht : T ⊆ s := filter_subset _ _
  have hn : T.Nonempty := ⟨a,mem_filter.mpr ⟨ha,Relation.ReflTransGen.refl⟩⟩
  have hc (x : Fin n × Fin n) (hx : x ∈ T) (y : Fin n × Fin n) (hy : y ∈ s)
      (h : x.1 = y.1 ∨ x.2 = y.2) : y ∈ T := by
    have hp : Relation.ReflTransGen (edgeStep s) a x := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨hy,hp.tail ⟨hy,h⟩⟩
  have hr := closedRows_iff.mp hs.1
  have hclosed : ClosedRows (transposePair n) T := closedRows_iff.mpr
    ⟨closed_on_component Prod.fst ht hr.1 (fun x hx y hy h => hc x hx y hy (Or.inl h)),
     closed_on_component Prod.snd ht hr.2 (fun x hx y hy h => hc x hx y hy (Or.inr h))⟩
  have hbt : b ∈ T := (hs.2.2 T ht hclosed hn).symm ▸ hb
  exact (mem_filter.mp hbt).2

private theorem entire_fiber (f : Fin n × Fin n → Fin n) (ht : t ⊆ s) (hs : twiceOn f s)
    (hc : ∀ i, (t.filter (fun e => f e = i)).card ≠ 1)
    {a b : Fin n × Fin n} (ha : a ∈ t) (hb : b ∈ s) (hab : f a = f b) : b ∈ t := by
  let T := t.filter (fun e => f e = f b)
  let S := s.filter (fun e => f e = f b)
  have hsub : T ⊆ S := fun _ hx =>
    mem_filter.mpr ⟨ht (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  have hp : 0 < T.card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hab⟩⟩
  have h₁ : T.card ≠ 1 := hc (f b)
  have h₂ : S.card = 0 ∨ S.card = 2 := hs (f b)
  have he := eq_of_subset_of_card_le hsub (by omega)
  have hb' : b ∈ T := he.symm ▸ (show b ∈ S from mem_filter.mpr ⟨hb,rfl⟩)
  exact (mem_filter.mp hb').1

private theorem circuit_of_connected (htwo : twoRegular s) (hc : edgeConnected s) :
    Circuit (transposePair n) s := by
  have hd := twoRegular_iff.mp htwo
  refine ⟨⟨hd.1.eligible,hd.2.eligible⟩,hc.1,?_⟩
  intro u hu hclosed hn
  obtain ⟨a,ha⟩ := hn
  have hrows := closedRows_iff.mp hclosed
  have hreach (b : Fin n × Fin n) (h : Relation.ReflTransGen (edgeStep s) a b) :
      b ∈ u := by
    induction h with
    | refl => exact ha
    | tail _ hxy ih =>
      rcases hxy with ⟨hy,hxy|hxy⟩
      · exact entire_fiber Prod.fst hu htwo.1 hrows.1 ih hy hxy
      · exact entire_fiber Prod.snd hu htwo.2 hrows.2 ih hy hxy
  exact Subset.antisymm hu (fun b hb => hreach b (hc.2 a (hu ha) b hb))

theorem mem_graphCycles_iff_connected :
    s ∈ graphCycles A d ↔
      s.card = d ∧ (∀ e ∈ s, e.2 ∈ A e.1) ∧ twoRegular s ∧ edgeConnected s := by
  rw [mem_graphCycles]
  exact ⟨fun h => ⟨h.1.1,h.2,twoRegular_iff.mpr h.1.2.doubleRows,connected_of_circuit h.1.2⟩,
    fun h => ⟨⟨h.1,circuit_of_connected h.2.2.1 h.2.2.2⟩,h.2.1⟩⟩

end Virial.RandomMatching.Inventory
