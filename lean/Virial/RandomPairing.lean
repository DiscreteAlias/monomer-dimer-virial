import Virial.RandomEnsemble

/-!
# Conditioning bipartite stub pairings on simplicity

At each vertex, label its incident edges by the local stubs. Two such
labellings, one for each side, determine exactly one stub permutation.
This identifies all fibres over regular graphs and gives their exact size.
The probability transfer at the end assumes a lower bound on simplicity.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical

namespace Virial.RandomMatching

abbrev Pairing (n r : ℕ) := Equiv.Perm (Fin n × Fin r)

/-- The support of a pairing. Parallel edges have the same image in this graph. -/
def pairGraph {n r : ℕ} (p : Pairing n r) : Adj n :=
  fun x => univ.image (fun i => (p (x,i)).1)

def reverseRows {n : ℕ} (A : Adj n) : Adj n :=
  fun y => univ.filter (fun x => y ∈ A x)

theorem mem_reverseRows {n : ℕ} {A : Adj n} {x y : Fin n} :
    x ∈ reverseRows A y ↔ y ∈ A x := by
  simp [reverseRows]

theorem mem_pairGraph {n r : ℕ} {p : Pairing n r} {x y : Fin n} :
    y ∈ pairGraph p x ↔ ∃ i : Fin r, (p (x,i)).1 = y := by
  simp [pairGraph]

theorem pairGraph_symm {n r : ℕ} (p : Pairing n r) :
    pairGraph p.symm = reverseRows (pairGraph p) := by
  funext y
  ext x
  rw [mem_reverseRows, mem_pairGraph, mem_pairGraph]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨(p.symm (y,b)).2, ?_⟩
    rw [← hb]
    change (p (p.symm (y,b))).1 = y
    rw [Equiv.apply_symm_apply]
  · rintro ⟨a, ha⟩
    refine ⟨(p (x,a)).2, ?_⟩
    rw [← ha]
    change (p.symm (p (x,a))).1 = x
    rw [Equiv.symm_apply_apply]

/-- A local labelling sends each stub bijectively to a member of its row. -/
abbrev StubLabels {n : ℕ} (r : ℕ) (A : Adj n) := ∀ x : Fin n, Fin r ≃ ↥(A x)

abbrev PairFiber {n : ℕ} (r : ℕ) (A : Adj n) :=
  {p : Pairing n r // pairGraph p = A}

private theorem extract_labels {n r : ℕ} {A : Adj n} (p : Pairing n r)
    (hp : pairGraph p = A) (hA : ∀ x, (A x).card = r) :
    ∃ u : StubLabels r A, ∀ x i, (u x i).val = (p (x,i)).1 := by
  let f : ∀ x : Fin n, Fin r → ↥(A x) := fun x i =>
    ⟨(p (x,i)).1, by rw [← hp]; exact mem_pairGraph.mpr ⟨i, rfl⟩⟩
  have hbij (x : Fin n) : Function.Bijective (f x) := by
    apply (Fintype.bijective_iff_surjective_and_card (f x)).mpr
    constructor
    · rintro ⟨y, hy⟩
      have hy' : y ∈ pairGraph p x := by rw [hp]; exact hy
      obtain ⟨i, hi⟩ := mem_pairGraph.mp hy'
      exact ⟨i, Subtype.ext hi⟩
    · rw [Fintype.card_fin, Fintype.card_coe, hA]
  exact ⟨fun x => Equiv.ofBijective (f x) (hbij x), fun _ _ => rfl⟩

/-- No two stubs at any given left vertex lead to the same right vertex. -/
def SimplePair {n r : ℕ} (p : Pairing n r) : Prop :=
  ∀ x : Fin n, Function.Injective (fun i : Fin r => (p (x,i)).1)

private theorem simplePair_symm {n r : ℕ} {p : Pairing n r} (h : SimplePair p) :
    SimplePair p.symm := by
  intro y b c hbc
  let s := p.symm (y,b)
  let t := p.symm (y,c)
  have hx : s.1 = t.1 := hbc
  have hi : s.2 = t.2 := by
    apply h s.1
    change (p s).1 = (p (s.1,t.2)).1
    rw [hx]
    change (p s).1 = (p t).1
    simp [s, t]
  have hst : p.symm (y,b) = p.symm (y,c) := Prod.ext hx hi
  exact congrArg Prod.snd (p.symm.injective hst)

theorem simplePair_iff_regular {n r : ℕ} {p : Pairing n r} :
    SimplePair p ↔ Regular r (pairGraph p) := by
  constructor
  · intro h
    constructor
    · intro x
      rw [pairGraph, card_image_of_injective _ (h x), card_univ, Fintype.card_fin]
    · intro y
      change (reverseRows (pairGraph p) y).card = r
      rw [← pairGraph_symm, pairGraph, card_image_of_injective _ (simplePair_symm h y),
        card_univ, Fintype.card_fin]
  · intro h
    obtain ⟨u, hu⟩ := extract_labels p rfl h.1
    intro x a b hab
    apply (u x).injective
    apply Subtype.ext
    rw [hu, hu]
    exact hab

private abbrev Incident {n : ℕ} (A : Adj n) :=
  {e : Fin n × Fin n // e.2 ∈ A e.1}

private def leftInc {n r : ℕ} {A : Adj n} (u : StubLabels r A) :
    (Fin n × Fin r) ≃ Incident A where
  toFun s := ⟨(s.1, (u s.1 s.2).val), (u s.1 s.2).property⟩
  invFun e := (e.val.1, (u e.val.1).symm ⟨e.val.2, e.property⟩)
  left_inv := by
    rintro ⟨x, a⟩
    change (x, (u x).symm (u x a)) = (x, a)
    rw [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨⟨x,y⟩, he⟩
    apply Subtype.ext
    change (x, (u x ((u x).symm ⟨y,he⟩)).val) = (x,y)
    rw [Equiv.apply_symm_apply]

private def rightInc {n r : ℕ} {A : Adj n} (v : StubLabels r (reverseRows A)) :
    (Fin n × Fin r) ≃ Incident A where
  toFun s := ⟨((v s.1 s.2).val, s.1), mem_reverseRows.mp (v s.1 s.2).property⟩
  invFun e := (e.val.2, (v e.val.2).symm ⟨e.val.1, mem_reverseRows.mpr e.property⟩)
  left_inv := by
    rintro ⟨y, b⟩
    change (y, (v y).symm (v y b)) = (y, b)
    rw [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨⟨x,y⟩, he⟩
    apply Subtype.ext
    change ((v y ((v y).symm ⟨x,mem_reverseRows.mpr he⟩)).val, y) = (x,y)
    rw [Equiv.apply_symm_apply]

private def assemblePair {n r : ℕ} {A : Adj n}
    (labels : StubLabels r A × StubLabels r (reverseRows A)) : PairFiber r A :=
  ⟨(leftInc labels.1).trans (rightInc (A := A) labels.2).symm, by
    funext x
    ext y
    rw [mem_pairGraph]
    change (∃ i, (labels.1 x i).val = y) ↔ y ∈ A x
    constructor
    · rintro ⟨i, rfl⟩
      exact (labels.1 x i).property
    · intro hy
      refine ⟨(labels.1 x).symm ⟨y,hy⟩, ?_⟩
      rw [Equiv.apply_symm_apply]⟩

/-- Exactly one pairing per independent choice of local labels at all vertices. -/
def labelsEquivFiber {n r : ℕ} {A : Adj n} (hA : Regular r A) :
    (StubLabels r A × StubLabels r (reverseRows A)) ≃ PairFiber r A :=
  Equiv.ofBijective (assemblePair (r := r) (A := A)) (by
    constructor
    · intro u v huv
      have e := congrArg Subtype.val huv
      apply Prod.ext
      · funext x
        apply Equiv.ext
        intro a
        apply Subtype.ext
        exact congrArg (fun p : Pairing n r => (p (x,a)).1) e
      · funext y
        apply Equiv.ext
        intro b
        apply Subtype.ext
        exact congrArg (fun p : Pairing n r => (p.symm (y,b)).1) e
    · rintro ⟨p, hp⟩
      obtain ⟨u, hu⟩ := extract_labels p hp hA.1
      have hp' : pairGraph p.symm = reverseRows A := by rw [pairGraph_symm, hp]
      obtain ⟨v, hv⟩ := extract_labels p.symm hp' hA.2
      refine ⟨⟨u,v⟩, ?_⟩
      apply Subtype.ext
      apply Equiv.ext
      rintro ⟨x,a⟩
      let R := rightInc (A := A) v
      apply R.injective
      change R (R.symm (leftInc u (x,a))) = R (p (x,a))
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      change (x, (u x a).val) = ((v (p (x,a)).1 (p (x,a)).2).val, (p (x,a)).1)
      rw [hu, hv]
      change (x, (p (x,a)).1) = ((p.symm (p (x,a))).1, (p (x,a)).1)
      rw [Equiv.symm_apply_apply])

private def relabelRows {n : ℕ} (r : ℕ) {A B : Adj n}
    (h : ∀ x, (A x).card = (B x).card) : StubLabels r A ≃ StubLabels r B :=
  Equiv.piCongrRight fun x =>
    Equiv.equivCongr (Equiv.refl (Fin r)) (Finset.equivOfCardEq (h x))

/-- Relabel incident edges independently at each vertex to transport one fibre to another. -/
def pairFiberEquiv {n r : ℕ} {A B : Adj n} (ha : Regular r A) (hb : Regular r B) :
    PairFiber r A ≃ PairFiber r B :=
  let e := relabelRows r (A := A) (B := B) (fun x => (ha.1 x).trans (hb.1 x).symm)
  let f := relabelRows r (A := reverseRows A) (B := reverseRows B)
    (fun y => (ha.2 y).trans (hb.2 y).symm)
  (labelsEquivFiber ha).symm.trans ((Equiv.prodCongr e f).trans (labelsEquivFiber hb))

private theorem card_stubLabels {n r : ℕ} {A : Adj n} (ha : ∀ x, (A x).card = r) :
    Fintype.card (StubLabels r A) = r.factorial ^ n := by
  have hc (x : Fin n) : Fintype.card (Fin r ≃ ↥(A x)) = r.factorial := by
    let e : Fin r ≃ ↥(A x) := Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_coe, ha])
    rw [Fintype.card_equiv e, Fintype.card_fin]
  unfold StubLabels
  rw [Fintype.card_pi]
  simp only [hc, prod_const, card_univ, Fintype.card_fin]

theorem card_pairFiber {n r : ℕ} {A : Adj n} (ha : Regular r A) :
    (univ.filter (fun p : Pairing n r => pairGraph p = A)).card =
      r.factorial ^ (2*n) := by
  calc
    _ = Fintype.card (PairFiber r A) :=
      (Fintype.card_subtype (fun p : Pairing n r => pairGraph p = A)).symm
    _ = _ := by
      rw [← Fintype.card_congr (labelsEquivFiber ha), Fintype.card_prod,
        card_stubLabels ha.1, card_stubLabels (A := reverseRows A) ha.2, two_mul, pow_add]

/-- The subset of a finite sample space on which a predicate holds. -/
def eventSet {α : Type*} (s : Finset α) (P : α → Prop) : Finset α := s.filter P

theorem mem_eventSet {α : Type*} {s : Finset α} {P : α → Prop} {a : α} :
    a ∈ eventSet s P ↔ a ∈ s ∧ P a := by
  simp only [eventSet, mem_filter]

/-- Count simple pairings above any prescribed subset of the regular graphs. -/
theorem card_simple_event (n r : ℕ) (P : Adj n → Prop) :
    (eventSet univ (fun p : Pairing n r => SimplePair p ∧ P (pairGraph p))).card =
      ((graphs n r).filter P).card * r.factorial ^ (2*n) := by
  have he : eventSet univ (fun p : Pairing n r => SimplePair p ∧ P (pairGraph p)) =
      univ.filter (fun p : Pairing n r => pairGraph p ∈ (graphs n r).filter P) := by
    ext p
    simp [mem_eventSet, simplePair_iff_regular, mem_graphs]
  rw [he, ← sum_card_fiberwise_eq_card_filter]
  calc
    _ = ∑ _A ∈ (graphs n r).filter P, r.factorial ^ (2*n) := by
      refine sum_congr rfl ?_
      intro A ha
      exact card_pairFiber (mem_graphs.mp (mem_filter.mp ha).1)
    _ = _ := by simp

theorem card_simple_pairings (n r : ℕ) :
    (eventSet univ (SimplePair (n := n) (r := r))).card =
      (graphs n r).card * r.factorial ^ (2*n) := by
  simpa using card_simple_event n r (fun _ => True)

def pairingFraction (n r : ℕ) (Q : Pairing n r → Prop) : ℝ :=
  ((eventSet univ Q).card : ℝ) / Fintype.card (Pairing n r)

private theorem card_pairings_pos (n r : ℕ) : 0 < (Fintype.card (Pairing n r) : ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩)

theorem simplicity_pos {n r : ℕ} (hrn : r ≤ n) :
    0 < pairingFraction n r SimplePair := by
  unfold pairingFraction
  rw [card_simple_pairings]
  exact div_pos (Nat.cast_pos.mpr (Nat.mul_pos (card_pos.mpr (graphs_nonempty hrn))
    (pow_pos (Nat.factorial_pos r) _))) (card_pairings_pos n r)

/-- Conditioning the uniform permutation on simplicity gives the uniform fixed-side law. -/
theorem pairing_conditional {n r : ℕ} (hrn : r ≤ n) (P : Adj n → Prop) :
    pairingFraction n r (fun p => SimplePair p ∧ P (pairGraph p)) /
      pairingFraction n r SimplePair = fraction n r P := by
  apply (div_eq_iff (simplicity_pos hrn).ne').mpr
  have hg : 0 < ((graphs n r).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (graphs_nonempty hrn))
  unfold pairingFraction fraction
  rw [card_simple_event, card_simple_pairings, Nat.cast_mul, Nat.cast_mul,
    ← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hg.ne']

private theorem complement_fraction {α : Type*} (s : Finset α) (hs : 0 < s.card)
    (P : α → Prop) :
    ((eventSet s (fun a => ¬P a)).card : ℝ) / s.card =
      1 - ((eventSet s P).card : ℝ) / s.card := by
  have hp : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs
  have he : ((eventSet s P).card : ℝ) + ((eventSet s (fun a => ¬P a)).card : ℝ) = s.card := by
    have h : eventSet s (fun a => ¬P a) = s.filter (fun a => ¬P a) := by
      ext a
      simp only [mem_eventSet, mem_filter]
    rw [h]
    unfold eventSet
    exact_mod_cast card_filter_add_card_filter_not (s := s) P
  apply eq_sub_iff_add_eq.mpr
  rw [← add_div, add_comm, he, div_self hp.ne']

private theorem graphFraction_compl {n r : ℕ} (hrn : r ≤ n) (P : Adj n → Prop) :
    fraction n r (fun A => ¬P A) = 1 - fraction n r P :=
  complement_fraction (graphs n r) (card_pos.mpr (graphs_nonempty hrn)) P

private theorem pairingFraction_compl (n r : ℕ) (Q : Pairing n r → Prop) :
    pairingFraction n r (fun p => ¬Q p) = 1 - pairingFraction n r Q := by
  have hs : 0 < (univ : Finset (Pairing n r)).card := card_pos.mpr
    ⟨Equiv.refl _, mem_univ _⟩
  simpa only [pairingFraction, card_univ] using complement_fraction univ hs Q

/-- A good pairing need only imply the desired graph property when simple. -/
theorem fraction_transfer_bound {n r : ℕ} {c : ℝ} (hrn : r ≤ n) (hc : 0 < c)
    (hs : c ≤ pairingFraction n r SimplePair) {P : Adj n → Prop}
    {Q : Pairing n r → Prop} (hgood : ∀ p, SimplePair p → Q p → P (pairGraph p)) :
    1 - fraction n r P ≤ (1 - pairingFraction n r Q) / c := by
  have he : pairingFraction n r (fun p => SimplePair p ∧ ¬P (pairGraph p)) =
      (1 - fraction n r P) * pairingFraction n r SimplePair := by
    have h := (div_eq_iff (simplicity_pos hrn).ne').mp
      (pairing_conditional hrn (fun A => ¬P A))
    rw [graphFraction_compl hrn P] at h
    exact h
  rw [le_div_iff₀ hc]
  refine (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr (fraction_le_one n r P))).trans ?_
  rw [← he, ← pairingFraction_compl]
  unfold pairingFraction
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsub : eventSet univ (fun p : Pairing n r => SimplePair p ∧ ¬P (pairGraph p)) ⊆
      eventSet univ (fun p : Pairing n r => ¬Q p) := by
    intro p hp
    obtain ⟨_, hsp, hbad⟩ := mem_eventSet.mp hp
    exact mem_eventSet.mpr ⟨mem_univ _, fun hq => hbad (hgood p hsp hq)⟩
  exact_mod_cast card_le_card hsub

/-- Transfer a probability-one limit to the uniform simple bipartite model. -/
theorem typical_of_pairings {r : ℕ} {c : ℝ} (hc : 0 < c)
    (hs : ∀ᶠ n : ℕ in atTop, c ≤ pairingFraction n r SimplePair)
    (P : ∀ n, Adj n → Prop) (Q : ∀ n, Pairing n r → Prop)
    (hgood : ∀ n p, SimplePair p → Q n p → P n (pairGraph p))
    (hq : Tendsto (fun n => pairingFraction n r (Q n)) atTop (𝓝 1)) :
    Tendsto (fun n => fraction n r (P n)) atTop (𝓝 1) := by
  have hzero : Tendsto (fun n => (1 - pairingFraction n r (Q n)) / c) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hq).div_const c
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [hs, eventually_ge_atTop r,
      hzero.eventually (gt_mem_nhds (sub_pos.mpr ha))] with n hs' hrn h
    have hh := fraction_transfer_bound hrn hc hs' (P := P n) (Q := Q n) (hgood n)
    change (1 - pairingFraction n r (Q n)) / c < 1 - a at h
    linarith
  · intro a ha
    exact Eventually.of_forall fun n => (fraction_le_one n r (P n)).trans_lt ha

end Virial.RandomMatching
