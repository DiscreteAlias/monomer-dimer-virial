import Virial.RandomPairing

/-!
# Matching counts on a labelled pairing

A paired edge is named by its left stub. A matching selects left stubs with
distinct blocks on each side. Two full choices of one stub per block contain
a prescribed matching in exactly `r^(n-i) * r^(n-i)` ways.
-/

noncomputable section
open Finset
open scoped Classical

namespace Virial.RandomMatching

variable {n r : ℕ}

/-- Distinct first coordinates after applying a permutation of the stubs. -/
def StubDistinct (p : Pairing n r) (s : Finset (Fin n × Fin r)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, (p a).1 = (p b).1 → a = b

def IsStubMatching (p : Pairing n r) (s : Finset (Fin n × Fin r)) : Prop :=
  StubDistinct (Equiv.refl _) s ∧ StubDistinct p s

def stubSets (p : Pairing n r) (i : ℕ) : Finset (Finset (Fin n × Fin r)) :=
  univ.filter (fun s => s.card = i ∧ IsStubMatching p s)

/-- Count matched sets of labelled edges, retaining parallel-edge choices. -/
def stubCount (p : Pairing n r) (i : ℕ) : ℕ := (stubSets p i).card

theorem mem_stubSets {p : Pairing n r} {i : ℕ} {s : Finset (Fin n × Fin r)} :
    s ∈ stubSets p i ↔ s.card = i ∧ IsStubMatching p s := by
  simp [stubSets]

private def stubEdge (p : Pairing n r) (a : Fin n × Fin r) : Fin n × Fin n :=
  (a.1, (p a).1)

private theorem stubEdge_injective {p : Pairing n r} (hp : SimplePair p) :
    Function.Injective (stubEdge p) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  have hxy : x = y := congrArg Prod.fst h
  subst y
  have hab : a = b := hp x (congrArg Prod.snd h)
  rw [hab]

private theorem matching_image_iff {p : Pairing n r} (hp : SimplePair p)
    (s : Finset (Fin n × Fin r)) :
    IsMatching (pairGraph p) (s.image (stubEdge p)) ↔ IsStubMatching p s := by
  have hi (a : Fin n × Fin r) (ha : a ∈ s) :
      stubEdge p a ∈ s.image (stubEdge p) := mem_image.mpr ⟨a, ha, rfl⟩
  constructor
  · intro h
    exact ⟨fun a ha b hb he => stubEdge_injective hp
        (h.2.1 _ (hi a ha) _ (hi b hb) he),
      fun a ha b hb he => stubEdge_injective hp
        (h.2.2 _ (hi a ha) _ (hi b hb) he)⟩
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨a, _, rfl⟩ := mem_image.mp he
      exact mem_pairGraph.mpr ⟨a.2, rfl⟩
    · intro e he d hd hed
      obtain ⟨a, ha, rfl⟩ := mem_image.mp he
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hd
      exact congrArg (stubEdge p) (h.1 a ha b hb hed)
    · intro e he d hd hed
      obtain ⟨a, ha, rfl⟩ := mem_image.mp he
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hd
      exact congrArg (stubEdge p) (h.2 a ha b hb hed)

/-- Project each labelled edge to its pair of endpoints. Simplicity makes
this a bijection on matchings of every size. -/
theorem stubCount_nat_of_simple {p : Pairing n r} (hp : SimplePair p) (i : ℕ) :
    stubCount p i = (matchingSets (pairGraph p) i).card := by
  have hinj := stubEdge_injective hp
  unfold stubCount
  refine card_bij (fun s _ => s.image (stubEdge p)) ?_ ?_ ?_
  · intro s hs
    rw [mem_matchingSets, card_image_of_injective _ hinj, matching_image_iff hp]
    exact mem_stubSets.mp hs
  · intro s _ t _ hst
    change s.image (stubEdge p) = t.image (stubEdge p) at hst
    have hm (u : Finset (Fin n × Fin r)) (a : Fin n × Fin r) :
        stubEdge p a ∈ u.image (stubEdge p) ↔ a ∈ u := by
      constructor
      · intro h
        obtain ⟨b, hb, hba⟩ := mem_image.mp h
        rw [← hinj hba]
        exact hb
      · exact fun ha => mem_image.mpr ⟨a, ha, rfl⟩
    ext a
    rw [← hm s a, hst, hm]
  · intro t ht
    obtain ⟨hc, hm⟩ := mem_matchingSets.mp ht
    let s := univ.filter (fun a => stubEdge p a ∈ t)
    have he : s.image (stubEdge p) = t := by
      ext e
      constructor
      · intro h
        obtain ⟨a, ha, rfl⟩ := mem_image.mp h
        exact (mem_filter.mp ha).2
      · intro h
        obtain ⟨b, hb⟩ := mem_pairGraph.mp (hm.1 e h)
        have hbe : stubEdge p (e.1,b) = e := Prod.ext rfl hb
        exact mem_image.mpr ⟨(e.1,b), mem_filter.mpr ⟨mem_univ _, by rw [hbe]; exact h⟩, hbe⟩
    refine ⟨s, mem_stubSets.mpr ⟨?_, ?_⟩, he⟩
    · rw [← card_image_of_injective s hinj, he, hc]
    · rw [← matching_image_iff hp, he]
      exact hm

theorem stubCount_of_simple {p : Pairing n r} (hp : SimplePair p) (i : ℕ) :
    (stubCount p i : ℝ) = matchingCount (pairGraph p) i := by
  rw [stubCount_nat_of_simple hp, matchingCount]

/-- One left stub for each vertex. -/
def stubGraph (f : Fin n → Fin r) : Finset (Fin n × Fin r) :=
  univ.filter (fun a => f a.1 = a.2)

theorem mem_stubGraph {f : Fin n → Fin r} {a : Fin n × Fin r} :
    a ∈ stubGraph f ↔ f a.1 = a.2 := by
  simp [stubGraph]

theorem card_stubGraph (f : Fin n → Fin r) : (stubGraph f).card = n := by
  have he : stubGraph f = univ.image (fun x => (x, f x)) := by
    ext a
    rw [mem_stubGraph, mem_image]
    constructor
    · exact fun h => ⟨a.1, mem_univ _, Prod.ext rfl h⟩
    · rintro ⟨x, _, rfl⟩
      rfl
  have hinj : Function.Injective (fun x => (x, f x)) := by
    intro x y h
    exact congrArg Prod.fst h
  rw [he, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

/-- Left stubs selected by both choices, after transporting the right choice back. -/
def stubOverlap (p : Pairing n r) (f g : Fin n → Fin r) : Finset (Fin n × Fin r) :=
  stubGraph f ∩ (stubGraph g).image p.symm

theorem mem_stubOverlap {p : Pairing n r} {f g : Fin n → Fin r} {a : Fin n × Fin r} :
    a ∈ stubOverlap p f g ↔ f a.1 = a.2 ∧ g (p a).1 = (p a).2 := by
  have he : a ∈ (stubGraph g).image p.symm ↔ p a ∈ stubGraph g := by
    constructor
    · intro h
      obtain ⟨b, hb, rfl⟩ := mem_image.mp h
      rw [Equiv.apply_symm_apply]
      exact hb
    · exact fun h => mem_image.mpr ⟨p a, h, p.symm_apply_apply a⟩
  rw [stubOverlap, mem_inter, he, mem_stubGraph, mem_stubGraph]

/-- All choices on one side that contain the prescribed stubs. -/
def stubExtensions (p : Pairing n r) (s : Finset (Fin n × Fin r)) :
    Finset (Fin n → Fin r) :=
  univ.filter (fun f => ∀ a ∈ s, f (p a).1 = (p a).2)

theorem mem_stubExtensions {p : Pairing n r} {s : Finset (Fin n × Fin r)}
    {f : Fin n → Fin r} :
    f ∈ stubExtensions p s ↔ ∀ a ∈ s, f (p a).1 = (p a).2 := by
  simp [stubExtensions]

theorem stubDistinct_of_extension {p : Pairing n r} {s : Finset (Fin n × Fin r)}
    {f : Fin n → Fin r} (hf : f ∈ stubExtensions p s) : StubDistinct p s := by
  intro a ha b hb he
  have h := mem_stubExtensions.mp hf
  apply p.injective
  refine Prod.ext he ?_
  rw [← h a ha, ← h b hb, he]

/-- Restriction to unoccupied vertices gives a bijection to arbitrary choices there. -/
theorem card_stubExtensions {p : Pairing n r} {s : Finset (Fin n × Fin r)}
    (hd : StubDistinct p s) : (stubExtensions p s).card = r ^ (n - s.card) := by
  let t := s.image (fun a => (p a).1)
  let u := (univ : Finset (Fin n)) \ t
  have ht : t.card = s.card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    exact hd a ha b hb hab
  have hu : u.card = n - s.card := by
    unfold u
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, ht]
  have hsize : (univ : Finset (↥u → Fin r)).card = r ^ (n - s.card) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hu]
  rw [← hsize]
  refine card_bij (fun f _ => fun x : ↥u => f x.val) ?_ ?_ ?_
  · intro f _
    exact mem_univ _
  · intro f hf g hg he
    funext x
    by_cases hx : x ∈ t
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      exact (mem_stubExtensions.mp hf a ha).trans (mem_stubExtensions.mp hg a ha).symm
    · exact congrFun he ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩
  · intro h _
    have hex (x : Fin n) (hx : x ∈ t) : ∃ a ∈ s, (p a).1 = x :=
      mem_image.mp hx
    let f : Fin n → Fin r := fun x =>
      if hx : x ∈ t then (p (Classical.choose (hex x hx))).2
      else h ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩
    have hf : f ∈ stubExtensions p s := by
      apply mem_stubExtensions.mpr
      intro a ha
      have hx : (p a).1 ∈ t := mem_image.mpr ⟨a, ha, rfl⟩
      dsimp only [f]
      rw [dif_pos hx]
      obtain ⟨hb, he⟩ := Classical.choose_spec (hex _ hx)
      rw [hd _ hb a ha he]
    refine ⟨f, hf, ?_⟩
    funext x
    have hx : x.val ∉ t := (mem_sdiff.mp x.property).2
    change f x.val = h x
    dsimp only [f]
    rw [dif_neg hx]

private theorem subset_stubOverlap {p : Pairing n r} {s : Finset (Fin n × Fin r)}
    {f g : Fin n → Fin r} :
    s ⊆ stubOverlap p f g ↔
      f ∈ stubExtensions (Equiv.refl _) s ∧ g ∈ stubExtensions p s := by
  rw [mem_stubExtensions, mem_stubExtensions]
  constructor
  · intro h
    exact ⟨fun _ ha => (mem_stubOverlap.mp (h ha)).1,
      fun _ ha => (mem_stubOverlap.mp (h ha)).2⟩
  · rintro ⟨hf, hg⟩ a ha
    exact mem_stubOverlap.mpr ⟨hf a ha, hg a ha⟩

private def extensionIndicator (p : Pairing n r) (s : Finset (Fin n × Fin r))
    (f : Fin n → Fin r) : ℕ := if f ∈ stubExtensions p s then 1 else 0

private theorem sum_extensionIndicator (p : Pairing n r) (s : Finset (Fin n × Fin r)) :
    (∑ f : Fin n → Fin r, extensionIndicator p s f) = (stubExtensions p s).card := by
  have he : univ.filter (fun f => f ∈ stubExtensions p s) = stubExtensions p s := by
    ext f
    simp
  simp only [extensionIndicator, sum_boole, Nat.cast_id, he]

private theorem choose_stubOverlap (p : Pairing n r) (f g : Fin n → Fin r) (i : ℕ) :
    (stubOverlap p f g).card.choose i =
      ∑ s ∈ stubSets p i, extensionIndicator (Equiv.refl _) s f * extensionIndicator p s g := by
  have he : powersetCard i (stubOverlap p f g) =
      (stubSets p i).filter (fun s =>
        f ∈ stubExtensions (Equiv.refl _) s ∧ g ∈ stubExtensions p s) := by
    ext s
    rw [mem_powersetCard, subset_stubOverlap, mem_filter, mem_stubSets]
    constructor
    · rintro ⟨⟨hf, hg⟩, hc⟩
      exact ⟨⟨hc, stubDistinct_of_extension hf, stubDistinct_of_extension hg⟩, hf, hg⟩
    · rintro ⟨⟨hc, _⟩, hf, hg⟩
      exact ⟨⟨hf, hg⟩, hc⟩
  rw [← card_powersetCard, he]
  calc
    _ = ∑ s ∈ stubSets p i, if f ∈ stubExtensions (Equiv.refl _) s ∧
          g ∈ stubExtensions p s then (1 : ℕ) else 0 := by
      simp only [sum_boole, Nat.cast_id]
    _ = _ := by
      refine sum_congr rfl ?_
      intro s _
      by_cases hf : f ∈ stubExtensions (Equiv.refl _) s <;> simp [extensionIndicator, hf]

/-- Double count triples of two full choices and a size-`i` subset of their overlap. -/
theorem sum_choose_stubOverlap (p : Pairing n r) (i : ℕ) :
    (∑ f : Fin n → Fin r, ∑ g : Fin n → Fin r, (stubOverlap p f g).card.choose i) =
      stubCount p i * r^(n-i) * r^(n-i) := by
  let e : Pairing n r := Equiv.refl _
  calc
    _ = ∑ f : Fin n → Fin r, ∑ g : Fin n → Fin r, ∑ s ∈ stubSets p i,
          extensionIndicator e s f * extensionIndicator p s g := by
      refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
      exact choose_stubOverlap p f g i
    _ = ∑ f : Fin n → Fin r, ∑ s ∈ stubSets p i, ∑ g : Fin n → Fin r,
          extensionIndicator e s f * extensionIndicator p s g := by
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ s ∈ stubSets p i, ∑ f : Fin n → Fin r, ∑ g : Fin n → Fin r,
          extensionIndicator e s f * extensionIndicator p s g := sum_comm
    _ = ∑ _s ∈ stubSets p i, r^(n-i) * r^(n-i) := by
      refine sum_congr rfl ?_
      intro s hs
      obtain ⟨hc, hd, hp⟩ := mem_stubSets.mp hs
      simp only [e, ← mul_sum, ← sum_mul, sum_extensionIndicator, card_stubExtensions hd,
        card_stubExtensions hp, hc]
    _ = _ := by simp [stubCount, mul_assoc]

private theorem sum_choose_stubGraph (n r i : ℕ) :
    n.choose i * r^n = stubCount (Equiv.refl (Fin n × Fin r)) i * r^(n-i) := by
  let e : Pairing n r := Equiv.refl _
  have h (f : Fin n → Fin r) : n.choose i =
      ∑ s ∈ stubSets e i, extensionIndicator e s f := by
    have he : stubOverlap e f f = stubGraph f := by
      ext a
      simp only [mem_stubOverlap, mem_stubGraph, e, Equiv.refl_apply, and_self]
    have hfg := choose_stubOverlap e f f i
    rw [he, card_stubGraph] at hfg
    refine hfg.trans (sum_congr rfl ?_)
    intro s _
    change extensionIndicator e s f * extensionIndicator e s f = extensionIndicator e s f
    by_cases hf : f ∈ stubExtensions e s <;> simp [extensionIndicator, hf]
  calc
    _ = ∑ _f : Fin n → Fin r, n.choose i := by
      simp [Nat.mul_comm]
    _ = ∑ f : Fin n → Fin r, ∑ s ∈ stubSets e i, extensionIndicator e s f :=
      sum_congr rfl fun f _ => h f
    _ = ∑ s ∈ stubSets e i, ∑ f : Fin n → Fin r, extensionIndicator e s f := sum_comm
    _ = ∑ _s ∈ stubSets e i, r^(n-i) := by
      refine sum_congr rfl ?_
      intro s hs
      obtain ⟨hc, _, hd⟩ := mem_stubSets.mp hs
      rw [sum_extensionIndicator, card_stubExtensions hd, hc]
    _ = _ := by simp [stubCount, e]

/-- An identity pairing allows an independent choice of local label at every selected row. -/
theorem stubCount_refl (n r i : ℕ) :
    stubCount (Equiv.refl (Fin n × Fin r)) i = n.choose i * r^i := by
  by_cases hr : r = 0
  · subst r
    have hempty (s : Finset (Fin n × Fin 0)) : s = ∅ := by
      ext a
      exact Fin.elim0 a.2
    cases i with
    | zero =>
      have he : stubSets (Equiv.refl (Fin n × Fin 0)) 0 = {∅} := by
        ext s
        rw [hempty s]
        simp [mem_stubSets, IsStubMatching, StubDistinct]
      simp [stubCount, he]
    | succ i =>
      have he : stubSets (Equiv.refl (Fin n × Fin 0)) (i+1) = ∅ := by
        ext s
        rw [hempty s]
        simp [mem_stubSets]
      simp [stubCount, he]
  · apply mul_right_cancel₀ (pow_pos (Nat.pos_of_ne_zero hr) (n-i)).ne'
    rw [← sum_choose_stubGraph, mul_assoc, ← pow_add]
    rcases le_or_gt i n with hi | hi
    · rw [show i + (n-i) = n by omega]
    · rw [Nat.choose_eq_zero_of_lt hi, zero_mul, zero_mul]

end Virial.RandomMatching
