import Virial.Actions
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Finite period quotients of a realized graph

Reduce a lattice basis modulo the period multiplier and retain the site
index inside the original cell. The geometric separation estimate makes
the resulting edge relation loopless. Translating the endpoints of an
edge together lifts its image at any prescribed representative.
-/

noncomputable section

namespace Virial

variable {V T E : Type} [AddCommGroup T] [NormedAddCommGroup E]

/-- A finite graph with exactly the fibers and edges of the quotient by
the `k`-fold period sublattice. -/
structure Volume (G : SimpleGraph V) (p : V → E) (L : T →+ E) (k : ℕ) where
  W : Type
  graph : SimpleGraph W
  finite : Fintype W
  dec : DecidableEq W
  loc : graph.LocallyFinite
  π : V → W
  surj : Function.Surjective π
  fibers : ∀ x y, π x = π y ↔ ∃ t, p y = k • L t + p x
  edges : ∀ a b, graph.Adj a b ↔ ∃ x y, π x = a ∧ π y = b ∧ G.Adj x y

attribute [instance] Volume.finite Volume.dec Volume.loc

namespace Realization

private lemma residues_iff {ι : Type} (u : T ≃+ (ι → ℤ)) (k : ℕ) (x y : T) :
    (fun i => (u x i : ZMod k)) = (fun i => (u y i : ZMod k)) ↔
      ∃ t : T, y = k • t + x := by
  constructor
  · intro h
    have hd (i : ι) : (k : ℤ) ∣ u y i - u x i :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun h i)
    choose a ha using hd
    refine ⟨u.symm a, u.injective ?_⟩
    rw [map_add, map_nsmul, u.apply_symm_apply]
    funext i
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    exact sub_eq_iff_eq_add.mp (ha i)
  · rintro ⟨t, rfl⟩
    funext i
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
    rw [map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, add_sub_cancel_right]
    exact dvd_mul_right _ _

variable [InnerProductSpace ℝ E] {G : SimpleGraph V} [G.LocallyFinite]
  {p : V → E} {L : T →+ E} {apart : V → V → Prop} {degree sites : ℕ} {gap outer : ℝ}

private lemma quotient_labels [FiniteDimensional ℝ E]
    (h : Realization G p apart L degree sites gap outer) {k : ℕ} (hk : 0 < k) :
    ∃ (W : Type) (_ : Finite W) (q : V → W), Function.Surjective q ∧
      ∀ x y, q x = q y ↔ ∃ t, p y = k • L t + p x := by
  classical
  letI : NeZero k := ⟨hk.ne'⟩
  letI : DiscreteTopology (Cell.vectors L) := h.periods.discrete_vectors
  let P : T →+ Cell.vectors L :=
    { toFun := fun t => ⟨L t, t, rfl⟩
      map_zero' := Subtype.ext (map_zero L)
      map_add' := fun x y => Subtype.ext (map_add L x y) }
  have hb : Function.Bijective P := by
    constructor
    · exact fun _ _ e => h.periods.faithful (congrArg Subtype.val e)
    · rintro ⟨x, t, rfl⟩
      exact ⟨t, rfl⟩
  let ι := Module.Free.ChooseBasisIndex ℤ (Cell.vectors L)
  let b := Module.Free.chooseBasis ℤ (Cell.vectors L)
  let u : T ≃+ (ι → ℤ) := (AddEquiv.ofBijective P hb).trans b.equivFun.toAddEquiv
  obtain ⟨f, hf⟩ := h.periods.indexing
  let c : V → (ι → ZMod k) × Fin sites := fun v =>
    (fun i => (u (f.symm v).1 i : ZMod k), (f.symm v).2)
  let q : V → Set.range c := fun v => ⟨c v, v, rfl⟩
  refine ⟨Set.range c, inferInstance, q, ?_, ?_⟩
  · rintro ⟨_, v, rfl⟩
    exact ⟨v, rfl⟩
  · intro v w
    obtain ⟨⟨x, i⟩, rfl⟩ := f.surjective v
    obtain ⟨⟨y, j⟩, rfl⟩ := f.surjective w
    rw [Subtype.ext_iff]
    simp only [q, c, f.symm_apply_apply, Prod.mk.injEq, residues_iff]
    constructor
    · rintro ⟨⟨t, rfl⟩, rfl⟩
      exact ⟨t, by rw [hf, hf x, map_add, map_nsmul, add_assoc]⟩
    · rintro ⟨t, ht⟩
      have he : (y, j) = (k • t + x, i) := by
        apply f.injective
        apply h.oneToOne
        rw [ht, hf x, hf (k • t + x), map_add, map_nsmul, add_assoc]
      obtain ⟨hy, hj⟩ := Prod.mk.inj he
      exact ⟨⟨t, hy⟩, hj.symm⟩

private lemma short_period_eq (h : Realization G p apart L degree sites gap outer)
    {m k : ℕ} (hk : m * 2 + 6 ≤ k) {x y : V} (hd : dist (p x) (p y) ≤ (m : ℝ) + 2)
    (he : ∃ t, p y = k • L t + p x) : x = y := by
  obtain ⟨t, ht⟩ := he
  by_cases hz : t = 0
  · apply h.oneToOne
    simpa [hz] using ht.symm
  have hlen : 1 / 2 ≤ ‖L t‖ := by
    nlinarith only [h.periods.discrete t hz, norm_nonneg (L t)]
  rw [dist_comm, dist_eq_norm, ht, add_sub_cancel_right, ← Nat.cast_smul_eq_nsmul ℝ,
    norm_smul, Real.norm_natCast] at hd
  have hlow := mul_le_mul_of_nonneg_left hlen (Nat.cast_nonneg k)
  have hk' : (m : ℝ) * 2 + 6 ≤ k := by exact_mod_cast hk
  linarith only [hd, hlow, hk']

/-- A finite period quotient exists at every scale in the exhaustion. -/
theorem volume [FiniteDimensional ℝ E] (h : Realization G p apart L degree sites gap outer)
    {k : ℕ} (hk : 6 ≤ k) : Nonempty (Volume G p L k) := by
  classical
  obtain ⟨W, hW, q, hq, hf⟩ := h.quotient_labels (k := k) (by omega)
  letI : Finite W := hW
  let H : SimpleGraph W :=
    { Adj := fun a b => ∃ x y, q x = a ∧ q y = b ∧ G.Adj x y
      symm := by
        rintro _ _ ⟨x, y, hx, hy, hxy⟩
        exact ⟨y, x, hy, hx, hxy.symm⟩
      loopless := by
        constructor
        rintro _ ⟨x, y, hx, hy, hxy⟩
        have hd : dist (p x) (p y) ≤ ((0 : ℕ) : ℝ) + 2 := by
          norm_num [(h.contact _ _).mp hxy]
        exact hxy.ne (h.short_period_eq (m := 0) hk hd ((hf x y).mp (hx.trans hy.symm))) }
  exact ⟨⟨W, H, Fintype.ofFinite _, Classical.decEq _, fun _ => Fintype.ofFinite _,
    q, hq, hf, fun _ _ => Iff.rfl⟩⟩

private lemma lift_edge (h : Realization G p apart L degree sites gap outer)
    {k : ℕ} (Q : Volume G p L k) (x : V) (b : Q.W) :
    Q.graph.Adj (Q.π x) b ↔ ∃ y, Q.π y = b ∧ G.Adj x y := by
  rw [Q.edges]
  constructor
  · rintro ⟨a, c, ha, hc, hac⟩
    obtain ⟨t, ht⟩ := (Q.fibers a x).mp ha
    obtain ⟨y, hy⟩ := (h.periods.translated (k • t) (p c)).mpr ⟨c, rfl⟩
    rw [map_nsmul] at hy
    refine ⟨y, ((Q.fibers c y).mpr ⟨t, hy⟩).symm.trans hc, ?_⟩
    rw [h.contact, ht, hy, dist_add_left]
    exact (h.contact _ _).mp hac
  · rintro ⟨y, hy, hxy⟩
    exact ⟨x, y, rfl, hy, hxy⟩

/-- Center the projection at a prescribed pair of roots. Edges lift at
every vertex and no two vertices at distance at most `m + 2` coalesce. -/
theorem volume_map (h : Realization G p apart L degree sites gap outer)
    {m k : ℕ} (hk : m * 2 + 6 ≤ k) (Q : Volume G p L k) (r : V) (w : Q.W) :
    ∃ φ : V → Q.W, φ r = w ∧
      (∀ x y, Q.graph.Adj (φ x) y ↔ ∃ u, φ u = y ∧ G.Adj x u) ∧
      ∀ x y, dist (p x) (p y) ≤ (m : ℝ) + 2 → φ x = φ y → x = y := by
  obtain ⟨v, hv⟩ := Q.surj w
  obtain ⟨g, f, hg, hf⟩ := h.automorphism r v
  refine ⟨fun x => Q.π (g x), (congrArg Q.π hg).trans hv, ?_, ?_⟩
  · intro x y
    rw [h.lift_edge]
    constructor
    · rintro ⟨a, ha, hadj⟩
      obtain ⟨u, rfl⟩ := g.surjective a
      exact ⟨u, ha, g.map_adj_iff.mp hadj⟩
    · rintro ⟨u, hu, hadj⟩
      exact ⟨g u, hu, g.map_adj_iff.mpr hadj⟩
  · intro x y hd he
    apply g.injective
    refine h.short_period_eq hk ?_ ((Q.fibers _ _).mp he)
    rwa [hf, hf, f.dist_eq]

/-- Every neighbor in the quotient is the image of a neighbor at the chosen root. -/
theorem volume_degree (h : Realization G p apart L degree sites gap outer)
    {k : ℕ} (hk : 6 ≤ k) (Q : Volume G p L k) (r : V) (w : Q.W) :
    (Q.graph.neighborFinset w).card ≤ degree := by
  obtain ⟨φ, hφ, he, _⟩ := h.volume_map (m := 0) hk Q r w
  have hs : Q.graph.neighborFinset w ⊆ (G.neighborFinset r).image φ := by
    intro y hy
    rw [Q.graph.mem_neighborFinset, ← hφ, he] at hy
    obtain ⟨u, hu, hadj⟩ := hy
    exact Finset.mem_image.mpr ⟨u, (G.mem_neighborFinset _ _).mpr hadj, hu⟩
  calc
    _ ≤ ((G.neighborFinset r).image φ).card := Finset.card_le_card hs
    _ ≤ (G.neighborFinset r).card := Finset.card_image_le
    _ = degree := h.regular r

end Realization

end Virial
