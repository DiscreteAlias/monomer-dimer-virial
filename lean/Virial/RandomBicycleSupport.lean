import Virial.RandomCircuitOverlap

/-!
# Shared vertices of two excess-one supports

Left stubs are edge identities, so parallel edges survive intersection.
Vertices are tagged by side. The common vertex set can be larger than
the vertices of the common edges.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle

abbrev Vertex (n : ℕ) := Fin n ⊕ Fin n

variable {n d : ℕ} {p : Pairing n d} {s t u : EdgeSet n d} {W : Finset (Vertex n)}

def vertices (p : Pairing n d) (s : EdgeSet n d) : Finset (Vertex n) :=
  (occupiedRows s).disjSum (occupiedRows (s.image p))

def row (s : EdgeSet n d) (i : Fin n) := s.filter (fun a => a.1 = i)

def deg (p : Pairing n d) (s : EdgeSet n d) : Vertex n → ℕ :=
  Sum.elim (fun i => (row s i).card) (fun i => (row (s.image p) i).card)

theorem mem_vertices {v : Vertex n} : v ∈ vertices p s ↔ deg p s v ≠ 0 := by
  cases v <;> simp [vertices,deg,row,mem_occupiedRows]

theorem vertices_card (p : Pairing n d) (s : EdgeSet n d) :
    (vertices p s).card = (occupiedRows s).card + (occupiedRows (s.image p)).card := by
  simp [vertices]

theorem vertices_mono (p : Pairing n d) (h : s ⊆ t) : vertices p s ⊆ vertices p t := by
  have hl : occupiedRows s ⊆ occupiedRows t := image_mono _ h
  have hr : occupiedRows (s.image p) ⊆ occupiedRows (t.image p) :=
    image_mono _ (image_mono _ h)
  intro v
  cases v <;> simp only [vertices,mem_disjSum_inl,mem_disjSum_inr]
  · exact fun h => hl h
  · exact fun h => hr h

theorem vertices_union (p : Pairing n d) (s t : EdgeSet n d) :
    vertices p (s ∪ t) = vertices p s ∪ vertices p t := by
  ext v
  cases v <;> simp [vertices,occupiedRows,image_union]

theorem handshake (p : Pairing n d) (s : EdgeSet n d) :
    ∑ v ∈ vertices p s, deg p s v = 2 * s.card := by
  rw [vertices,sum_disjSum]
  change (∑ i ∈ occupiedRows s, (row s i).card) +
    (∑ i ∈ occupiedRows (s.image p), (row (s.image p) i).card) = _
  unfold row
  rw [sum_occupiedRows, sum_occupiedRows, card_image_of_injective _ p.injective, two_mul]

theorem deg_ge (hc : ClosedRows p s) {v : Vertex n} (hv : v ∈ vertices p s) :
    2 ≤ deg p s v := by
  have h := mem_vertices.mp hv
  cases v with
  | inl i =>
    change (row s i).card ≠ 0 at h
    change 2 ≤ (row s i).card
    have h' : (row s i).card ≠ 1 := hc.1 i
    omega
  | inr i =>
    change (row (s.image p) i).card ≠ 0 at h
    change 2 ≤ (row (s.image p) i).card
    have h' : (row (s.image p) i).card ≠ 1 := hc.2 i
    omega

private theorem row_diff (h : u ⊆ s) (i : Fin n) :
    (row (s \ u) i).card + (row u i).card = (row s i).card := by
  have he : row (s \ u) i = row s i \ row u i := by
    ext a
    simp only [row,mem_filter,mem_sdiff]
    tauto
  rw [he]
  exact card_sdiff_add_card_eq_card (fun a ha =>
    mem_filter.mpr ⟨h (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩)

theorem deg_diff (p : Pairing n d) (h : u ⊆ s) (v : Vertex n) :
    deg p (s \ u) v + deg p u v = deg p s v := by
  cases v with
  | inl i => exact row_diff h i
  | inr i =>
    have he : (s \ u).image p = s.image p \ u.image p := by
      ext y
      obtain ⟨x,rfl⟩ := p.surjective y
      simp only [mem_sdiff, mem_image, p.injective.eq_iff, exists_eq_right]
    change (row ((s \ u).image p) i).card + _ = _
    rw [he]
    exact row_diff (image_mono _ h) i

/-- Connectivity is given by the absence of a cut into vertex-disjoint
nonempty edge sets. -/
structure Support (p : Pairing n d) (s : EdgeSet n d) : Prop where
  closed : ClosedRows p s
  size : s.card = (vertices p s).card + 1
  connected : ∀ u ⊆ s, u.Nonempty → u ≠ s →
    ∃ v ∈ vertices p u, v ∈ vertices p (s \ u)

/-- Edges of the extension are counted once at each old endpoint. -/
def attaches (p : Pairing n d) (s u : EdgeSet n d) (W : Finset (Vertex n)) :=
  ∑ v ∈ W, deg p (s \ u) v

/-- Total degree above two on the new vertices. -/
def branching (p : Pairing n d) (s : EdgeSet n d) (W : Finset (Vertex n)) :=
  ∑ v ∈ vertices p s \ W, (deg p s v - 2)

theorem budget (hs : Support p s) (hu : u ⊆ s) (ho : vertices p u ⊆ W)
    (hw : W ⊆ vertices p s) :
    attaches p s u W + branching p s W + 2*u.card = 2*W.card + 2 := by
  have hold : attaches p s u W + 2*u.card = ∑ v ∈ W, deg p s v := by
    have hm : ∑ v ∈ W, deg p u v = 2*u.card := by
      rw [← handshake p u]
      exact (sum_subset ho fun v _ hv => by
        by_contra hn
        exact hv (mem_vertices.mpr hn)).symm
    rw [attaches, ← hm, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => deg_diff p hu v
  have hnew : branching p s W + 2 * (vertices p s \ W).card =
      ∑ v ∈ vertices p s \ W, deg p s v := by
    rw [branching, show 2 * (vertices p s \ W).card =
        ∑ _v ∈ vertices p s \ W, 2 by simp [Nat.mul_comm], ← sum_add_distrib]
    exact sum_congr rfl fun v hv => Nat.sub_add_cancel (deg_ge hs.closed (mem_sdiff.mp hv).1)
  have hall := sum_sdiff hw (f := deg p s)
  rw [handshake, hs.size] at hall
  have hc := card_sdiff_add_card_eq_card hw
  omega

theorem attaches_pos (hs : Support p s) (hu : u ⊆ s) (hne : u.Nonempty)
    (hproper : u ≠ s) (ho : vertices p u ⊆ W) : 0 < attaches p s u W := by
  obtain ⟨v,hv,hv'⟩ := hs.connected u hu hne hproper
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero (mem_vertices.mp hv'))
    (single_le_sum (f := deg p (s \ u)) (fun _ _ => Nat.zero_le _) (ho hv))

/-- Every proper edge subgraph has nonpositive excess, even if disconnected. -/
theorem proper (hs : Support p s) (hu : u ⊆ s) (hlt : u ≠ s) :
    u.card ≤ (vertices p u).card := by
  by_cases hne : u.Nonempty
  · have a := attaches_pos hs hu hne hlt (Subset.rfl : vertices p u ⊆ vertices p u)
    have b := budget hs hu Subset.rfl (vertices_mono p hu)
    omega
  · rw [not_nonempty_iff_eq_empty.mp hne,card_empty]
    exact Nat.zero_le _

theorem common_le (hs : Support p s) (ht : Support p t) (hne : s ≠ t) :
    (s ∩ t).card ≤ (vertices p s ∩ vertices p t).card := by
  have h : s ∩ t ≠ s := by
    intro he
    have hst : s ⊆ t := he ▸ (inter_subset_right : s ∩ t ⊆ t)
    have hp := proper ht hst hne
    have := hs.size
    omega
  exact (proper hs inter_subset_left h).trans (card_le_card (subset_inter
    (vertices_mono p inter_subset_left) (vertices_mono p inter_subset_right)))

theorem union_size (hs : Support p s) (ht : Support p t) :
    (s ∪ t).card + (s ∩ t).card =
    (vertices p (s ∪ t)).card + (vertices p s ∩ vertices p t).card + 2 := by
  rw [vertices_union,card_union_add_card_inter,card_union_add_card_inter,hs.size,ht.size]
  omega

/-- In the critical intersection no common vertex can be isolated. -/
theorem common_exact (hs : Support p s) (ht : Support p t) (hne : s ≠ t)
    (he : (s ∩ t).card = (vertices p s ∩ vertices p t).card) :
    vertices p (s ∩ t) = vertices p s ∩ vertices p t := by
  have hp : s ∩ t ≠ s := by
    intro h
    have hst : s ⊆ t := h ▸ (inter_subset_right : s ∩ t ⊆ t)
    have := proper ht hst hne
    have := hs.size
    omega
  exact eq_of_subset_of_card_le (subset_inter (vertices_mono p inter_subset_left)
    (vertices_mono p inter_subset_right)) (he.symm.le.trans (proper hs inter_subset_left hp))

/-- Two attachment incidences and no new branch, or one incidence and
exactly one unit of branching. Applies separately to either completion. -/
theorem two_cases (hs : Support p s) (ht : Support p t) (hne : s ≠ t)
    (hm : (vertices p s ∩ vertices p t).Nonempty)
    (he : (s ∩ t).card = (vertices p s ∩ vertices p t).card) :
    let W := vertices p s ∩ vertices p t
    (attaches p s (s ∩ t) W = 2 ∧ branching p s W = 0) ∨
    (attaches p s (s ∩ t) W = 1 ∧ branching p s W = 1) := by
  have ho := (common_exact hs ht hne he).le
  have hlt : s ∩ t ≠ s := by
    intro h
    have hst : s ⊆ t := h ▸ (inter_subset_right : s ∩ t ⊆ t)
    have := proper ht hst hne
    have := hs.size
    omega
  have ha := attaches_pos hs inter_subset_left (card_pos.mp (he.symm ▸ card_pos.mpr hm)) hlt ho
  have hb := budget hs inter_subset_left ho inter_subset_left
  dsimp only
  omega

end Virial.RandomMatching.Bicycle
