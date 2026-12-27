import Virial.Network
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic

/-!
# Period cells and contact graphs

The period map is additive and has a uniform gap at zero. The cell
indexing is an equivalence, so it describes every translate exactly once.
Cardinalities always refer to the exhibited group of translations.
-/

noncomputable section

namespace Virial

variable {E V T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup T]

/-- A full-rank discrete translation lattice with m sites per cell.
All nonzero shifts have squared length at least 1/2 in our units. -/
structure Cell (p : V → E) (L : T →+ E) (m : ℕ) : Prop where
  spans : Submodule.span ℝ (Set.range L) = ⊤
  discrete : ∀ t : T, t ≠ 0 → 1 / 2 ≤ ‖L t‖ ^ 2
  indexing : ∃ f : T × Fin m ≃ V, ∀ t i, p (f (t, i)) = L t + p (f (0, i))

namespace Cell

variable {p : V → E} {L : T →+ E} {m : ℕ}

theorem make {R : Type*} [Fintype R] (e : T × R ≃ V) (card : Fintype.card R = m)
    (acts : ∀ t i, p (e (t,i)) = L t + p (e (0,i)))
    (span : Submodule.span ℝ (Set.range L) = ⊤)
    (gap : ∀ t : T, t ≠ 0 → 1 / 2 ≤ ‖L t‖ ^ 2) : Cell p L m :=
  ⟨span, gap, (Equiv.prodCongr (Equiv.refl T) (Fintype.equivFinOfCardEq card).symm).trans e,
    fun t i => acts t ((Fintype.equivFinOfCardEq card).symm i)⟩

theorem faithful (h : Cell p L m) : Function.Injective L := by
  intro x y e
  by_contra hn
  have a := h.discrete _ (sub_ne_zero.mpr hn)
  rw [map_sub, e, sub_self, norm_zero] at a
  norm_num at a

theorem translated (h : Cell p L m) (t : T) (x : E) :
    L t + x ∈ Set.range p ↔ x ∈ Set.range p := by
  obtain ⟨f, hf⟩ := h.indexing
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨⟨s,i⟩, rfl⟩ := f.surjective v
    refine ⟨f (s - t, i), ?_⟩
    rw [hf, map_sub, sub_add_eq_add_sub, ← hf, hv, add_sub_cancel_left]
  · rintro ⟨v, rfl⟩
    obtain ⟨⟨s,i⟩, rfl⟩ := f.surjective v
    exact ⟨f (t+s, i), by rw [hf, hf s, map_add, add_assoc]⟩

/-- Each orbit meets exactly one of the m representatives, with a unique
translation. This uses injectivity of the actual Euclidean placement. -/
theorem unique (h : Cell p L m) (hp : Function.Injective p) :
    ∃ a : Fin m → E, ∀ x ∈ Set.range p, ∃! ti : T × Fin m, x = L ti.1 + a ti.2 := by
  obtain ⟨f, hf⟩ := h.indexing
  refine ⟨fun i => p (f (0, i)), ?_⟩
  rintro _ ⟨v,rfl⟩
  obtain ⟨⟨s,i⟩, rfl⟩ := f.surjective v
  refine ⟨(s,i), hf s i, ?_⟩
  rintro ⟨t,j⟩ hj
  exact f.injective (hp ((hf t j).trans hj.symm))

theorem infinite (h : Cell p L m) (t : T) (ht : t ≠ 0) (v : V) :
    (Set.range p).Infinite := by
  have he : L t ≠ 0 := fun e => ht (h.faithful (e.trans (map_zero L).symm))
  have inj : Function.Injective (fun k : ℕ => L (k • t) + p v) := by
    intro a b e
    have eq := congrArg norm (add_right_cancel e : L (a • t) = L (b • t))
    rw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
      norm_smul, norm_smul, Real.norm_natCast, Real.norm_natCast] at eq
    exact_mod_cast mul_right_cancel₀ (norm_ne_zero_iff.mpr he) eq
  exact Set.infinite_of_injective_forall_mem inj (fun k =>
    (h.translated (k • t) _).mpr ⟨v, rfl⟩)

end Cell

/-- Exact contacts, the attained global and interblock squared gaps, and
transitivity by isometries of the whole Euclidean ambient space. -/
structure Realization (G : SimpleGraph V) [G.LocallyFinite] (p : V → E)
    (apart : V → V → Prop) (L : T →+ E) (degree sites : ℕ) (gap outer : ℝ) : Prop where
  infinite : (Set.range p).Infinite
  oneToOne : Function.Injective p
  separation : ∀ u v, u ≠ v → 1 ≤ dist (p u) (p v)
  contact : ∀ u v, G.Adj u v ↔ dist (p u) (p v) = 1
  connected : G.Connected
  bipartite : G.IsBipartite
  regular : G.IsRegularOfDegree degree
  periods : Cell p L sites
  transitive : ∀ u v, ∃ f : E ≃ᵢ E, Set.BijOn f (Set.range p) (Set.range p) ∧ f (p u) = p v
  nonedges : ∀ u v, u ≠ v → ¬ G.Adj u v → gap ≤ dist (p u) (p v) ^ 2
  across : ∀ u v, apart u v → ¬ G.Adj u v → outer ≤ dist (p u) (p v) ^ 2
  minima : (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ dist (p u) (p v) ^ 2 = gap) ∧
    (∃ u v, apart u v ∧ ¬ G.Adj u v ∧ dist (p u) (p v) ^ 2 = outer)

theorem assemble {G : SimpleGraph V} [G.LocallyFinite] {p : V → E}
    {apart : V → V → Prop} {L : T →+ E} {degree sites : ℕ} {gap outer : ℝ}
    (hcell : Cell p L sites) (t : T) (ht : t ≠ 0)
    (hc : G.Connected) (hb : G.IsBipartite) (hd : G.IsRegularOfDegree degree)
    (hs : ∀ u v, ∃ f : E ≃ᵢ E, Set.BijOn f (Set.range p) (Set.range p) ∧ f (p u) = p v)
    (hg : 1 < gap)
    (hu : ∀ {u v}, G.Adj u v → dist (p u) (p v) = 1)
    (hl : ∀ {u v}, u ≠ v → ¬ G.Adj u v → gap ≤ dist (p u) (p v) ^ 2)
    (ha : ∀ {u v}, apart u v → ¬ G.Adj u v → outer ≤ dist (p u) (p v) ^ 2)
    (hm : (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ dist (p u) (p v) ^ 2 = gap) ∧
      (∃ u v, apart u v ∧ ¬ G.Adj u v ∧ dist (p u) (p v) ^ 2 = outer)) :
    Realization G p apart L degree sites gap outer := by
  have sep (u v : V) (hne : u ≠ v) : 1 ≤ dist (p u) (p v) := by
    by_cases had : G.Adj u v
    · exact (hu had).ge
    · nlinarith only [hl hne had, hg, dist_nonneg (x := p u) (y := p v)]
  refine ⟨hcell.infinite t ht hm.1.choose, ?_, sep, ?_, hc, hb, hd, hcell, hs,
    fun _ _ => hl, fun _ _ => ha, hm⟩
  · intro u v e
    by_contra ne
    have h := sep u v ne
    rw [e, dist_self] at h
    norm_num at h
  · intro u v
    refine ⟨hu, fun h => ?_⟩
    by_contra na
    have ne : u ≠ v := by
      rintro rfl
      simp at h
    have h' := hl ne na
    rw [h, one_pow] at h'
    exact hg.not_ge h'

end Virial
