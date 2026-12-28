import Virial.RandomPoissonTransfer
import Virial.RandomSimpleCyclesParity

/-!
# From simple bipartite cycle counts to the pairing inventory

The edges of the complete bipartite graph are pairs (left, right). Swapping
the coordinates reads right incidences. A cycle is a minimal nonempty edge
set without singleton rows on either side. We count each edge set once.
Restricting these sets to the adjacency matrix permits ambient chords.

For a simple pairing, forgetting both stub labels identifies these cycles
with the circuits used by the coefficient expansion. Thus a probability
bound on the uniform graph law transfers without any conditioning loss.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inventory

variable {n r m d : ℕ} {p : Pairing n r}

def transposePair (n : ℕ) : Pairing n n := Equiv.prodComm _ _

theorem transposePair_simple (n : ℕ) : SimplePair (transposePair n) :=
  fun _ _ _ h => h

/-- Unoriented cycles, indexed by their number of edges. -/
def graphCycles (A : Adj n) (d : ℕ) : Finset (EdgeSet n n) :=
  (circuits (transposePair n) d).filter (fun s => ∀ e ∈ s, e.2 ∈ A e.1)

theorem mem_graphCycles {A : Adj n} {s : EdgeSet n n} :
    s ∈ graphCycles A d ↔
      (s.card = d ∧ Circuit (transposePair n) s) ∧ ∀ e ∈ s, e.2 ∈ A e.1 := by
  rw [graphCycles, mem_filter, mem_circuits]

def graphObserved (m : ℕ) (A : Adj n) : Vector m :=
  fun i => (graphCycles A i.val).card

theorem graphObserved_zero (A : Adj n) (i : Fin (m+1)) (h : ¬ (4 ≤ i.val ∧ Even i.val)) :
    graphObserved m A i = 0 := by
  by_contra hne
  obtain ⟨s,hs⟩ := card_pos.mp (Nat.pos_of_ne_zero hne :
    0 < (graphCycles A i.val).card)
  obtain ⟨⟨hd,hc⟩,_⟩ := mem_graphCycles.mp hs
  have he : Even i.val := hd ▸ hc.even_card
  have hp := card_pos.mpr hc.2.1
  have hn : i.val ≠ 2 := by
    intro hi
    have ht := (simple_iff_two (transposePair n)).mp (transposePair_simple n)
    exact (card_pos.mpr ⟨s,mem_circuits.mpr ⟨hd.trans hi,hc⟩⟩).ne' ht
  apply h
  refine ⟨?_,he⟩
  obtain ⟨a,ha⟩ := he
  omega

def edgeLabel (p : Pairing n r) (x : Fin n × Fin r) : Fin n × Fin n :=
  (x.1, (p x).1)

theorem edgeLabel_injective (hp : SimplePair p) : Function.Injective (edgeLabel p) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have he : a = b := congrArg Prod.fst h
  subst b
  have hi : i = j := hp a (congrArg Prod.snd h)
  rw [hi]

theorem closedRows_edgeLabel (hp : SimplePair p) (s : EdgeSet n r) :
    ClosedRows (transposePair n) (s.image (edgeLabel p)) ↔ ClosedRows p s := by
  have hinj := edgeLabel_injective hp
  have hl (i : Fin n) :
      ((s.image (edgeLabel p)).filter (fun x => x.1 = i)).card =
      (s.filter (fun x => x.1 = i)).card := by
    rw [filter_image, card_image_of_injective _ hinj]
    rfl
  have hr (i : Fin n) :
      (((s.image (edgeLabel p)).image (transposePair n)).filter (fun x => x.1 = i)).card =
      ((s.image p).filter (fun x => x.1 = i)).card := by
    rw [filter_image, card_image_of_injective _ (transposePair n).injective,
      filter_image, card_image_of_injective _ hinj,
      filter_image, card_image_of_injective _ p.injective]
    rfl
  simp only [ClosedRows, Eligible, hl, hr]

private theorem edge_subset {s t : EdgeSet n r} (hp : SimplePair p)
    (h : s.image (edgeLabel p) ⊆ t.image (edgeLabel p)) : s ⊆ t := by
  intro x hx
  obtain ⟨y,hy,he⟩ := mem_image.mp (h (mem_image.mpr ⟨x,hx,rfl⟩))
  exact (edgeLabel_injective hp he) ▸ hy

private theorem lift_subset (s : EdgeSet n r) (t : EdgeSet n n)
    (h : t ⊆ s.image (edgeLabel p)) :
    ∃ u ⊆ s, u.image (edgeLabel p) = t := by
  refine ⟨s.filter (fun x => edgeLabel p x ∈ t), filter_subset _ _, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (h hy)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩

theorem circuit_edgeLabel (hp : SimplePair p) (s : EdgeSet n r) :
    Circuit (transposePair n) (s.image (edgeLabel p)) ↔ Circuit p s := by
  constructor
  · rintro ⟨hclosed,hne,hmin⟩
    refine ⟨(closedRows_edgeLabel hp s).mp hclosed, ?_, ?_⟩
    · obtain ⟨e,he⟩ := hne
      obtain ⟨x,hx,_⟩ := mem_image.mp he
      exact ⟨x,hx⟩
    · intro t ht hc hn
      have he := hmin (t.image (edgeLabel p)) (image_mono _ ht)
        ((closedRows_edgeLabel hp t).mpr hc) (hn.image _)
      exact Subset.antisymm ht (edge_subset hp he.ge)
  · rintro ⟨hclosed,hne,hmin⟩
    refine ⟨(closedRows_edgeLabel hp s).mpr hclosed, hne.image _, ?_⟩
    intro t ht hc hn
    obtain ⟨u,hu,rfl⟩ := lift_subset s t ht
    obtain ⟨e,he⟩ := hn
    obtain ⟨x,hx,_⟩ := mem_image.mp he
    rw [hmin u hu ((closedRows_edgeLabel hp u).mp hc) ⟨x,hx⟩]

theorem graphCycles_card (hp : SimplePair p) (d : ℕ) :
    (graphCycles (pairGraph p) d).card = (circuits p d).card := by
  symm
  apply card_bij (fun s _ => s.image (edgeLabel p))
  · intro s hs
    obtain ⟨hd,hc⟩ := mem_circuits.mp hs
    refine mem_graphCycles.mpr ⟨⟨(card_image_of_injective _ (edgeLabel_injective hp)).trans hd,
      (circuit_edgeLabel hp s).mpr hc⟩,?_⟩
    intro e he
    obtain ⟨⟨a,i⟩,_,rfl⟩ := mem_image.mp he
    exact mem_pairGraph.mpr ⟨i,rfl⟩
  · intro s _ t _ he
    exact Subset.antisymm (edge_subset hp he.le) (edge_subset hp he.ge)
  · intro t ht
    obtain ⟨⟨hd,hc⟩,hA⟩ := mem_graphCycles.mp ht
    have h : t ⊆ (univ : EdgeSet n r).image (edgeLabel p) := by
      rintro ⟨a,b⟩ he
      obtain ⟨i,hi⟩ := mem_pairGraph.mp (hA (a,b) he)
      exact mem_image.mpr ⟨(a,i),mem_univ _,Prod.ext rfl hi⟩
    obtain ⟨s,_,he⟩ := lift_subset univ t h
    rw [← he, card_image_of_injective _ (edgeLabel_injective hp)] at hd
    rw [← he] at hc
    exact ⟨s,mem_circuits.mpr ⟨hd,(circuit_edgeLabel hp s).mp hc⟩,he⟩

theorem graphObserved_eq (hp : SimplePair p) (m : ℕ) :
    graphObserved m (pairGraph p) = observed m p := by
  funext i
  exact graphCycles_card hp i.val

theorem graphObserved_event (hrn : r ≤ n) (P : Vector m → Prop) :
    fraction n r (fun A => P (graphObserved m A)) =
      simpleProb n r (fun p => P (observed m p)) := by
  rw [← pairing_conditional hrn, simpleProb]
  have he : (fun p : Pairing n r => SimplePair p ∧ P (graphObserved m (pairGraph p))) =
      (fun p : Pairing n r => SimplePair p ∧ P (observed m p)) := by
    funext p
    by_cases hp : SimplePair p
    · rw [graphObserved_eq hp]
    · simp [hp]
  rw [he]

/-- An event bound under the uniform law on simple bipartite adjacency matrices. -/
def GraphCountBound (n r m : ℕ) (ε : ℝ) : Prop :=
  ∀ S : Finset (Vector m),
    fraction n r (fun A => graphObserved m A ∈ S) - ∑ v ∈ S, poisson r m v ≤ ε

theorem countBound_of_graph (hrn : r ≤ n) {ε : ℝ} (ht : GraphCountBound n r m ε) :
    CountBound n r m ε := by
  intro S _
  have h := ht S
  rw [graphObserved_event hrn (fun v => v ∈ S)] at h
  exact h

end Virial.RandomMatching.Inventory
