import Virial.Tilt
import Virial.HexSymmetry

/-!
# Euclidean symmetry of the tilted six-dimensional lift

Each generator preserves the horizontal and vertical factors. The linear
extension therefore respects both real scale factors. At each of the 36
representatives we check the center modulo the period lattice and the
integer numerator of the offset exactly, including its vertical phase.
-/

noncomputable section

namespace Virial.Hex.Tilt

private def frame (z w : Triple) : Space := scale z + (1 / 129 : ℝ) • embed w

private def Related (x y : Space) : Prop :=
  ∃ g : Space ≃ᵢ Space, Set.BijOn g (Set.range place) (Set.range place) ∧ g x = y

private theorem Related.refl (x : Space) : Related x x :=
  ⟨IsometryEquiv.refl _, Set.bijOn_id _, rfl⟩

private theorem Related.symm {x y : Space} (h : Related x y) : Related y x := by
  obtain ⟨g, hg, hxy⟩ := h
  exact ⟨g.symm, (Equiv.bijOn_symm (e := g.toEquiv)).mpr hg, g.symm_apply_eq.mpr hxy.symm⟩

private theorem Related.trans {x y z : Space} (h : Related x y) (k : Related y z) :
    Related x z := by
  obtain ⟨f, hf, hxy⟩ := h
  obtain ⟨g, hg, hyz⟩ := k
  exact ⟨f.trans g, hg.comp hf, by rw [IsometryEquiv.trans_apply, hxy, hyz]⟩

private theorem translate (t z w : Triple) :
    Related (frame z w) (frame (lattice t + z) w) := by
  have h (v : Triple) : Set.MapsTo (IsometryEquiv.addLeft (scale (lattice v)))
      (Set.range place) (Set.range place) := by
    rintro _ ⟨⟨⟨k, u⟩, b, i⟩, rfl⟩
    refine ⟨((k, v + u), b, i), ?_⟩
    simp [place, center, add_assoc]
  let g := IsometryEquiv.addLeft (scale (lattice t))
  have h' : Set.MapsTo g.symm (Set.range place) (Set.range place) := by
    simpa only [g, IsometryEquiv.addLeft_symm, map_neg] using h (-t)
  refine ⟨g, ⟨h t, g.injective.injOn, fun y hy => ⟨g.symm y, h' hy, g.apply_symm_apply y⟩⟩, ?_⟩
  simp [g, frame, add_assoc]

/-- Lift the motion of raw centers and the linear action on offsets together. -/
private theorem lift_motion (T : Triple → Triple) (d : Triple)
    (hE : ∀ z w, energy (T z - T w) = energy (z - w)) (h0 : T 0 = 0)
    (hsep : ∀ z, T (H z) = H (T z) ∧ T (V z) = V (T z)) :
    ∃ g : Space ≃ᵢ Space, ∀ z w, g (frame z w) = frame (d + T z) (T w) := by
  obtain ⟨L, hL⟩ := extend_linear T hE h0
  have hs (z : Triple) : L (scale z) = scale (T z) := by
    change L (P • embed (H z) + Y • embed (V z)) =
      P • embed (H (T z)) + Y • embed (V (T z))
    rw [map_add, map_smul, map_smul, hL, hL, (hsep z).1, (hsep z).2]
  refine ⟨L.toIsometryEquiv.trans (IsometryEquiv.addLeft (scale d)), ?_⟩
  intro z w
  change scale d + L (scale z + (1 / 129 : ℝ) • embed w) =
    scale (d + T z) + (1 / 129 : ℝ) • embed (T w)
  rw [map_add L, hs, map_smul, hL, map_add scale, add_assoc]

private abbrev Key := Bool × Phase × Label
private def loc (s : Key) : Triple := rep s.1 s.2.1
private def vec (s : Key) : Triple := body s.1 s.2.1 s.2.2
private def tile (b : Bool) (k : Phase) (i : Label) : Space := frame (rep b k) (body b k i)

/-- Period compatibility and exact representative checks imply inclusion.
A cycle of length two or three supplies a preimage of every point. -/
private theorem generator (T : Triple → Triple) (d : Triple) (act : Key → Key)
    (hE : ∀ z w, energy (T z - T w) = energy (z - w)) (h0 : T 0 = 0)
    (hsep : ∀ z, T (H z) = H (T z) ∧ T (V z) = V (T z))
    (hshift : ∀ t, ∃ v, ∀ z, T (lattice t + z) = lattice v + T z)
    (hcycle : ∀ z w, (d + T (d + T z) = z ∧ T (T w) = w) ∨
      (d + T (d + T (d + T z)) = z ∧ T (T (T w)) = w))
    (htest : ∀ (b : Bool) (k : Phase) (c : Bool) (i : Phase),
      let s : Key := (b, k, c, i)
      let z := d + T (loc s)
      lattice (unLattice (z - loc (act s))) + loc (act s) = z ∧ T (vec s) = vec (act s)) :
    ∀ s, Related (frame (loc s) (vec s)) (frame (loc (act s)) (vec (act s))) := by
  have htile (s : Key) :
      ∃ t, lattice t + loc (act s) = d + T (loc s) ∧ T (vec s) = vec (act s) := by
    obtain ⟨b, k, c, i⟩ := s
    exact ⟨_, htest b k c i⟩
  obtain ⟨g, hg⟩ := lift_motion T d hE h0 hsep
  have hm : Set.MapsTo g (Set.range place) (Set.range place) := by
    rintro _ ⟨⟨⟨k, t⟩, b, i⟩, rfl⟩
    let s : Key := (b, k, i)
    obtain ⟨v, hv⟩ := hshift t
    obtain ⟨w, hw, ht⟩ := htile s
    refine ⟨(((act s).2.1, v + w), (act s).1, (act s).2.2), ?_⟩
    change frame (lattice (v + w) + loc (act s)) (vec (act s)) =
      g (frame (lattice t + loc s) (vec s))
    rw [hg, hv, ht, map_add lattice, add_assoc, hw, add_left_comm]
  have hs : Set.SurjOn g (Set.range place) (Set.range place) := by
    rintro _ ⟨u, rfl⟩
    let z := center u.1 u.2.1
    let w := body u.2.1 u.1.1 u.2.2
    have h : frame z w ∈ Set.range place := ⟨u, rfl⟩
    change frame z w ∈ g '' Set.range place
    rcases hcycle z w with ⟨hz, hw⟩ | ⟨hz, hw⟩
    · exact ⟨_, hm h, by rw [hg, hg, hz, hw]⟩
    · exact ⟨_, hm (hm h), by rw [hg, hg, hg, hz, hw]⟩
  intro s
  have h : Related (frame (loc s) (vec s)) (frame (d + T (loc s)) (T (vec s))) :=
    ⟨g, ⟨hm, g.injective.injOn, hs⟩, hg _ _⟩
  obtain ⟨t, he, ht⟩ := htile s
  rw [← he, ht] at h
  exact h.trans (translate t _ _).symm

private def turn (a : Plane) : Plane := (-a.2, a.1 - a.2)
private def bar (a : Plane) : Plane := (a.1 - a.2, -a.2)

private def spin (z : Triple) : Triple := (turn z.1, turn z.2.1, turn z.2.2)
private def exchange (z : Triple) : Triple := (bar z.2.1, bar z.1, -bar z.2.2)
private def reverseSide (z : Triple) : Triple :=
  (-turn (bar z.1), -bar z.2.1, -bar z.2.2)
private def advance (z : Triple) : Triple := (turn z.1, turn z.2.1, turn (turn z.2.2))

section Generators

set_option maxHeartbeats 2000000

private theorem rotate_label (b : Bool) (k : Phase) (c : Bool) (i : Phase) :
    Related (tile b k (c, i)) (tile b k (c, i + 1)) := by
  refine generator spin 0 (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2 + 1))
    ?_ (by decide) ?_ ?_ ?_ ?_ (b, k, c, i)
  · intro z w
    simp [energy, Hex.sq, spin, turn]
    ring
  · intro z
    constructor <;> ext <;> simp [spin, turn, H, V]
  · intro t
    refine ⟨spin t, ?_⟩
    intro z
    ext <;> simp [spin, turn, lattice, piMul, nsmul_eq_mul] <;> ring
  · intro z w
    right
    constructor <;> ext <;> simp [spin, turn] <;> ring
  · decide +kernel

private theorem exchange_halves (b : Bool) (k : Phase) (c : Bool) (i : Phase) :
    Related (tile b k (c, i)) (tile b ((if b then 1 else 0) - k) (!c, -i)) := by
  refine generator exchange 0
    (fun s => (s.1, (if s.1 then 1 else 0) - s.2.1, !s.2.2.1, -s.2.2.2))
    ?_ (by decide) ?_ ?_ ?_ ?_ (b, k, c, i)
  · intro z w
    simp [energy, Hex.sq, exchange, bar]
    ring
  · intro z
    constructor <;> ext <;> simp [exchange, bar, H, V]
  · intro t
    refine ⟨(-turn (turn (bar t.2.1)), -turn (turn (bar t.1)), -bar t.2.2), ?_⟩
    intro z
    ext <;> simp [exchange, bar, turn, lattice, piMul, nsmul_eq_mul] <;> ring
  · intro z w
    left
    constructor <;> ext <;> simp [exchange, bar]
  · decide +kernel

private theorem switch_side (b : Bool) (k : Phase) (c : Bool) (i : Phase) :
    Related (tile b k (c, i)) (tile (!b) (-k) (c, (if c then 0 else 1) - i)) := by
  refine generator reverseSide ((0, 0), (1, 0), (-1, 0))
    (fun s => (!s.1, -s.2.1, s.2.2.1, (if s.2.2.1 then 0 else 1) - s.2.2.2))
    ?_ (by decide) ?_ ?_ ?_ ?_ (b, k, c, i)
  · intro z w
    simp [energy, Hex.sq, reverseSide, bar, turn]
    ring
  · intro z
    constructor <;> ext <;> simp [reverseSide, bar, turn, H, V]
  · intro t
    refine ⟨(bar t.1, turn (turn (bar t.2.1)), -(bar t.1 + bar t.2.2)), ?_⟩
    intro z
    ext <;> simp [reverseSide, bar, turn, lattice, piMul, nsmul_eq_mul] <;> ring
  · intro z w
    left
    constructor <;> ext <;> simp [reverseSide, bar, turn] <;> ring
  · decide +kernel

private theorem change_phase (b : Bool) (k : Phase) (c : Bool) (i : Phase) :
    Related (tile b k (c, i)) (tile b (k + 1) (c, i + 1)) := by
  refine generator advance ((1, 0), (-1, 0), (1, 1))
    (fun s => (s.1, s.2.1 + 1, s.2.2.1, s.2.2.2 + 1))
    ?_ (by decide) ?_ ?_ ?_ ?_ (b, k, c, i)
  · intro z w
    simp [energy, Hex.sq, advance, turn]
    ring
  · intro z
    constructor <;> ext <;> simp [advance, turn, H, V]
  · intro t
    refine ⟨(turn t.1, turn t.2.1, turn (turn (t.2.2 + t.1 - t.2.1))), ?_⟩
    intro z
    ext <;> simp [advance, turn, lattice, piMul, nsmul_eq_mul] <;> ring
  · intro z w
    right
    constructor <;> ext <;> simp [advance, turn] <;> ring
  · decide +kernel

end Generators

private theorem label_zero (b : Bool) (k : Phase) (c : Bool) (i : Phase) :
    Related (tile b k (c, i)) (tile b k (c, 0)) := by
  fin_cases i
  · exact Related.refl _
  · exact (rotate_label b k c 0).symm
  · exact rotate_label b k c 2

private theorem phase_zero (b : Bool) (k : Phase) (c : Bool) :
    Related (tile b k (c, 0)) (tile b 0 (c, 0)) := by
  have step (l : Phase) := (change_phase b l c 0).trans (label_zero b (l + 1) c (0 + 1))
  fin_cases k
  · exact Related.refl _
  · exact (step 0).symm
  · exact step 2

private theorem black_side (b c : Bool) :
    Related (tile b 0 (c, 0)) (tile false 0 (c, 0)) := by
  cases b
  · exact Related.refl _
  · exact (switch_side true 0 c 0).trans (label_zero false (-0) c _)

private theorem to_reference (u : Site) :
    Related (place u) (tile false 0 (false, 0)) := by
  obtain ⟨⟨k, t⟩, b, c, i⟩ := u
  refine (translate t (rep b k) (body b k (c, i))).symm.trans ?_
  refine (label_zero b k c i).trans ((phase_zero b k c).trans ((black_side b c).trans ?_))
  cases c
  · exact Related.refl _
  · exact exchange_halves false 0 true 0

/-- The isometries preserving the tilted point set act transitively on its sites. -/
theorem transitive (u v : Site) :
    ∃ f : Space ≃ᵢ Space, Set.BijOn f (Set.range place) (Set.range place) ∧
      f (place u) = place v :=
  (to_reference u).trans (to_reference v).symm

end Virial.Hex.Tilt
