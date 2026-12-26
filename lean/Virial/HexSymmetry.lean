import Virial.HexSpace
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Tactic.FinCases

/-!
# Symmetries of the untilted six-dimensional lift

We check integer identities on the full lattice and verify the induced
permutations of the 36 representatives modulo periods. Composing a
one-layer black shift with a rotation gives a phase-changing generator
of order three. This lets all the generators use a common proof of
surjectivity on the entire point set.
-/

noncomputable section

namespace Virial.Hex

private def cloud : Set Space := Set.range fun u => embed (point u)

private def Related (x y : Triple) : Prop :=
  ∃ g : Space ≃ᵢ Space, Set.BijOn g cloud cloud ∧ g (embed x) = embed y

private theorem Related.refl (x : Triple) : Related x x :=
  ⟨IsometryEquiv.refl _, Set.bijOn_id cloud, rfl⟩

private theorem Related.symm {x y : Triple} (h : Related x y) : Related y x := by
  obtain ⟨g, hg, hxy⟩ := h
  exact ⟨g.symm, (Equiv.bijOn_symm (e := g.toEquiv)).mpr hg, g.symm_apply_eq.mpr hxy.symm⟩

private theorem Related.trans {x y z : Triple} (h : Related x y) (k : Related y z) :
    Related x z := by
  obtain ⟨f, hf, hxy⟩ := h
  obtain ⟨g, hg, hyz⟩ := k
  exact ⟨f.trans g, hg.comp hf, by rw [IsometryEquiv.trans_apply, hxy, hyz]⟩

private theorem translate (t z : Triple) : Related z (shift t + z) := by
  have h (v : Triple) : Set.MapsTo (IsometryEquiv.addLeft (embed (shift v))) cloud cloud := by
    rintro _ ⟨⟨⟨k, u⟩, b, i⟩, rfl⟩
    refine ⟨((k, v + u), b, i), ?_⟩
    simp [point, add_assoc]
  let g := IsometryEquiv.addLeft (embed (shift t))
  have h' : Set.MapsTo g.symm cloud cloud := by
    simpa only [g, IsometryEquiv.addLeft_symm, map_neg] using h (-t)
  refine ⟨g, ⟨h t, g.injective.injOn, fun y hy => ⟨g.symm y, h' hy, g.apply_symm_apply y⟩⟩, ?_⟩
  exact (map_add embed _ _).symm

private abbrev Key := Bool × Phase × Label

private def tile (s : Key) : Triple := motif s.1 s.2.1 s.2.2

/-- The representative test only decodes a proposed displacement. The checked
equality itself witnesses that this displacement belongs to the period lattice. -/
private theorem generator (f : Triple → Triple) (r : Key → Key)
    (henergy : ∀ z w, energy (f z - f w) = energy (z - w))
    (hshift : ∀ t, ∃ v, ∀ z, f (shift t + z) = shift v + f z)
    (hcycle : ∀ z, f (f z) = z ∨ f (f (f z)) = z)
    (htest : ∀ (b : Bool) (k : Phase) (c : Bool) (i : Phase),
      let s : Key := (b, k, c, i)
      shift (decode (f (tile s) - tile (r s))) + tile (r s) = f (tile s)) :
    ∀ s, Related (tile s) (tile (r s)) := by
  have hmotif (s : Key) : ∃ t, f (tile s) = shift t + tile (r s) := by
    obtain ⟨b, k, c, i⟩ := s
    exact ⟨_, (htest b k c i).symm⟩
  obtain ⟨g, hg⟩ := extend f henergy
  have hm : Set.MapsTo g cloud cloud := by
    rintro _ ⟨⟨⟨k, t⟩, b, i⟩, rfl⟩
    let s : Key := (b, k, i)
    obtain ⟨v, hv⟩ := hshift t
    obtain ⟨w, hw⟩ := hmotif s
    refine ⟨(((r s).2.1, v + w), (r s).1, (r s).2.2), ?_⟩
    change embed (shift (v + w) + tile (r s)) = g (embed (shift t + tile s))
    rw [hg, hv, hw, map_add shift, add_assoc]
  have hs : Set.SurjOn g cloud cloud := by
    rintro _ ⟨u, rfl⟩
    have h : embed (point u) ∈ cloud := ⟨u, rfl⟩
    rcases hcycle (point u) with h₂ | h₃
    · exact ⟨_, hm h, by rw [hg, hg, h₂]⟩
    · exact ⟨_, hm (hm h), by rw [hg, hg, hg, h₃]⟩
  intro s
  have h : Related (tile s) (f (tile s)) := ⟨g, ⟨hm, g.injective.injOn, hs⟩, hg _⟩
  obtain ⟨t, ht⟩ := hmotif s
  rw [ht] at h
  exact h.trans (translate t _).symm

private def turn (a : Plane) : Plane := (-a.2, a.1 - a.2)
private def bar (a : Plane) : Plane := (a.1 - a.2, -a.2)

private def spin (z : Triple) : Triple := (turn z.1, turn z.2.1, turn z.2.2)

private def exchange (z : Triple) : Triple := (bar z.2.1, bar z.1, -bar z.2.2)

private def reverseSide (z : Triple) : Triple :=
  ((0, 0), (3, 0), (-1, 0)) - (turn (bar z.1), bar z.2.1, bar z.2.2)

private def advance (z : Triple) : Triple :=
  ((3, 0), (-3, 0), (1, 1)) + (turn z.1, turn z.2.1, turn (turn z.2.2))

section Generators

set_option maxHeartbeats 1200000

private theorem rotate_label (b : Bool) (k : Phase) (c : Bool) (i : Phase) :
    Related (motif b k (c, i)) (motif b k (c, i + 1)) := by
  refine generator spin (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2 + 1))
    ?_ ?_ ?_ ?_ (b, k, c, i)
  · intro z w
    simp [energy, Hex.sq, spin, turn]
    ring
  · intro t
    refine ⟨spin t, ?_⟩
    intro z
    ext <;> simp [spin, turn, shift, stretch, lattice, piMul, nsmul_eq_mul] <;> ring
  · intro z
    right
    ext <;> simp [spin, turn] <;> ring
  · decide +kernel

private theorem exchange_halves (b : Bool) (k : Phase) (c : Bool) (i : Phase) :
    Related (motif b k (c, i))
      (motif b ((if b then 1 else 0) - k) (!c, -i)) := by
  refine generator exchange
    (fun s => (s.1, (if s.1 then 1 else 0) - s.2.1, !s.2.2.1, -s.2.2.2))
    ?_ ?_ ?_ ?_ (b, k, c, i)
  · intro z w
    simp [energy, Hex.sq, exchange, bar]
    ring
  · intro t
    refine ⟨(-turn (turn (bar t.2.1)), -turn (turn (bar t.1)), -bar t.2.2), ?_⟩
    intro z
    ext <;> simp [exchange, bar, turn, shift, stretch, lattice, piMul, nsmul_eq_mul] <;> ring
  · intro z
    left
    ext <;> simp [exchange, bar] <;> ring
  · decide +kernel

private theorem switch_side (b : Bool) (k : Phase) (c : Bool) (i : Phase) :
    Related (motif b k (c, i))
      (motif (!b) (-k) (c, (if c then 0 else 1) - i)) := by
  refine generator reverseSide
    (fun s => (!s.1, -s.2.1, s.2.2.1, (if s.2.2.1 then 0 else 1) - s.2.2.2))
    ?_ ?_ ?_ ?_ (b, k, c, i)
  · intro z w
    simp [energy, Hex.sq, reverseSide, bar, turn]
    ring
  · intro t
    refine ⟨(bar t.1, turn (turn (bar t.2.1)), -(bar t.1 + bar t.2.2)), ?_⟩
    intro z
    ext <;> simp [reverseSide, bar, turn, shift, stretch, lattice, piMul, nsmul_eq_mul] <;> ring
  · intro z
    left
    ext <;> simp [reverseSide, bar, turn] <;> ring
  · decide +kernel

private theorem change_phase (b : Bool) (k : Phase) (c : Bool) (i : Phase) :
    Related (motif b k (c, i)) (motif b (k + 1) (c, i + 1)) := by
  refine generator advance (fun s => (s.1, s.2.1 + 1, s.2.2.1, s.2.2.2 + 1))
    ?_ ?_ ?_ ?_ (b, k, c, i)
  · intro z w
    simp [energy, Hex.sq, advance, turn]
    ring
  · intro t
    refine ⟨(turn t.1, turn t.2.1, turn (turn (t.2.2 + t.1 - t.2.1))), ?_⟩
    intro z
    ext <;> simp [advance, turn, shift, stretch, lattice, piMul, nsmul_eq_mul] <;> ring
  · intro z
    right
    ext <;> simp [advance, turn] <;> ring
  · decide +kernel

end Generators

private theorem label_zero (b : Bool) (k : Phase) (c : Bool) (i : Phase) :
    Related (motif b k (c, i)) (motif b k (c, 0)) := by
  fin_cases i
  · exact Related.refl _
  · exact (rotate_label b k c 0).symm
  · exact rotate_label b k c 2

private theorem phase_zero (b : Bool) (k : Phase) (c : Bool) :
    Related (motif b k (c, 0)) (motif b 0 (c, 0)) := by
  have step (l : Phase) := (change_phase b l c 0).trans (label_zero b (l + 1) c (0 + 1))
  fin_cases k
  · exact Related.refl _
  · exact (step 0).symm
  · exact step 2

private theorem black_side (b c : Bool) :
    Related (motif b 0 (c, 0)) (motif false 0 (c, 0)) := by
  cases b
  · exact Related.refl _
  · exact (switch_side true 0 c 0).trans (label_zero false (-0) c _)

private theorem to_reference (u : Site) :
    Related (point u) (motif false 0 (false, 0)) := by
  obtain ⟨⟨k, t⟩, b, c, i⟩ := u
  refine (translate t (motif b k (c, i))).symm.trans ?_
  refine (label_zero b k c i).trans ((phase_zero b k c).trans ((black_side b c).trans ?_))
  cases c
  · exact Related.refl _
  · exact exchange_halves false 0 true 0

/-- Every pair of sites is related by a Euclidean symmetry of the entire point set. -/
theorem transitive (u v : Site) :
    ∃ f : Space ≃ᵢ Space,
      Set.BijOn f (Set.range (fun s => embed (point s))) (Set.range (fun s => embed (point s))) ∧
      f (embed (point u)) = embed (point v) :=
  (to_reference u).trans (to_reference v).symm

end Virial.Hex
