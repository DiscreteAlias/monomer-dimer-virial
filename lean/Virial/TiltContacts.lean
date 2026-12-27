import Virial.TiltFar
import Virial.TiltVertical
import Virial.HexContacts

/-!
# Exhaustive contact classification in the tilted lift

The height above a projected unit step differs from the intended one
by a vertical period. This is where the nontrivial six-step cycles
affect distances. No truncation of the period group is used.
-/

noncomputable section

namespace Virial.Hex.Tilt

private theorem enV (z : Triple) : energy (V z) = sq z.2.2 := by
  change sq 0 + sq 0 + sq z.2.2 = _
  rw [show sq 0 = 0 by decide, zero_add, zero_add]

private theorem enH (z : Triple) : energy (H z) = sq z.1 + sq z.2.1 := by
  change sq z.1 + sq z.2.1 + sq 0 = _
  rw [show sq 0 = 0 by decide, add_zero]

private theorem proj (k : Phase) (i : Label) :
    (jump k i).1 = (offset i).1 ∧ (jump k i).2.1 = (offset i).2.1 := by
  rcases i with ⟨p,s⟩
  cases p <;> exact ⟨rfl,rfl⟩

private theorem same_fiber (x y : Index) (b c : Bool) (i j : Label)
    (h : sq ((center y c).1 - (center x b).1) +
      sq ((center y c).2.1 - (center x b).2.1) = 0)
    (ha : Apart (x,b,i) (y,c,j)) :
    3 ≤ dist (place (x,b,i)) (place (y,c,j)) ^ 2 := by
  have h₀ (a d : Plane) (e : sq a + sq d = 0) : a = 0 := by
    by_contra hn
    have hp := sq_pos a hn
    have hd := sq_nonneg_hex d
    omega
  obtain ⟨rfl, rfl | ⟨u, hu, hv⟩⟩ := fiber x y b c
    (sub_eq_zero.mp (h₀ _ _ h)) (sub_eq_zero.mp (h₀ _ _ ((add_comm _ _).trans h)))
  · exact (ha.elim (fun e => e rfl) (fun e => e rfl)).elim
  apply high
  rw [enV, Prod.snd_sub, Prod.snd_sub, hv]
  have hs : sq (3 • u) = 9 * sq u := by simp [Hex.sq, nsmul_eq_mul]; ring
  linarith only [hs, sq_pos u hu]

private theorem matching (x : Index) (l : Label) :
    dist (place (x,false,l)) (place (wiring.step false l x,true,l)) ^ 2 = 1 := by
  have h := metric x (wiring.step false l x) false true l l
  rw [jump_eq, add_sub_cancel_left, horizontal_correct,
    show (wiring.step false l x).1 = phase false x.1 l from rfl, at_match] at h
  linarith only [h]

private theorem positive (x y : Index) (b c : Bool) (i j l : Label)
    (h : (center y c).1 - (center x b).1 = (offset l).1)
    (g : (center y c).2.1 - (center x b).2.1 = (offset l).2.1)
    (he : ¬ wiring.graph.Adj (x,b,i) (y,c,j)) :
    3 ≤ dist (place (x,b,i)) (place (y,c,j)) ^ 2 := by
  obtain ⟨rfl,rfl⟩ := orient x y b c l h g
  let w := wiring.step false l x
  have ew : center w true = center x false + jump x.1 l := jump_eq x l
  have ha : (center y true).1 = (center w true).1 := by
    rw [ew, Prod.fst_add, (proj _ _).1, ← h]; abel
  have hb : (center y true).2.1 = (center w true).2.1 := by
    rw [ew, Prod.snd_add, Prod.fst_add, (proj _ _).2, ← g]; abel
  have hk : y.1 = phase false x.1 l := phase_of_fiber w y true ha
  have hh : H (center y true - center x false) = H (jump x.1 l) :=
    Prod.ext (h.trans (proj x.1 l).1.symm) (Prod.ext (g.trans (proj x.1 l).2.symm) rfl)
  have dm := metric x y false true i j
  rw [hh] at dm
  have hy : y = w ∨ ∃ u : Plane, u ≠ 0 ∧
      (center y true).2.2 - (center x false).2.2 = (jump x.1 l).2.2 + 3 • u := by
    rcases (fiber w y true true ha hb).2 with e | ⟨u, hu, e⟩
    · exact Or.inl e.symm
    · rw [ew, Prod.snd_add, Prod.snd_add] at e
      exact Or.inr ⟨u,hu,by rw [← e]; abel⟩
  by_cases hl : i = l ∧ j = l
  · obtain ⟨rfl', rfl''⟩ := hl
    subst i
    subst j
    rcases hy with e | ⟨u, hu, e⟩
    · exact (he (Or.inr (show (y,true,l) = (w,true,l) from by rw [e]))).elim
    have hv : V (center y true - center x false) =
        V (jump x.1 l) + (3 : ℕ) • (0,0,u) := by
      change ((0 : Plane), (0 : Plane), (center y true).2.2 - (center x false).2.2) =
        (0,0,(jump x.1 l).2.2) + (3 : ℕ) • ((0,0,u) : Triple)
      rw [e]; simp
    have hu' : 1 ≤ energy (0,0,u) := by
      change 1 ≤ sq 0 + sq 0 + sq u
      rw [show sq 0 = 0 by decide, zero_add, zero_add]
      exact sq_pos u hu
    rw [horizontal_correct, hk, vertical_offset, hv] at dm
    linarith only [dm, beyond_match _ _ (vertical_energy x.1 l) hu']
  · have ht : 1 ≤ energy (V (center y true - center x false)) := by
      rcases hy with e | ⟨u,hu,e⟩
      · rw [e, ew, add_sub_cancel_left, vertical_energy]
      · rw [enV, Prod.snd_sub, Prod.snd_sub, e]
        exact le_trans (by norm_num) (vertical x.1 l u hu)
    linarith only [dm, low x y i j ht, horizontal_wrong x.1 y.1 i j l hl]

theorem interblock {u v : Site} (ha : Apart u v) (he : ¬ wiring.graph.Adj u v) :
    3 ≤ dist (place u) (place v) ^ 2 := by
  rcases u with ⟨x, b, i⟩
  rcases v with ⟨y, c, j⟩
  let z := center y c - center x b
  have nn : 0 ≤ sq z.1 + sq z.2.1 := add_nonneg (sq_nonneg_hex _) (sq_nonneg_hex _)
  by_cases hf : 2 ≤ sq z.1 + sq z.2.1
  · exact far x y b c i j (by rw [enH]; exact hf)
  by_cases h : sq z.1 + sq z.2.1 = 0
  · exact same_fiber x y b c i j h ha
  have hu : sq z.1 + sq z.2.1 = 1 := by omega
  obtain ⟨l, ⟨hp,hq⟩ | ⟨hp,hq⟩⟩ := unit_horizontal z.1 z.2.1 hu
  · exact positive x y b c i j l hp hq he
  · rw [dist_comm]
    apply positive y x c b j i l _ _ (fun e => he e.symm)
    · rw [← hp]; exact (neg_sub _ _).symm
    · rw [← hq]; exact (neg_sub _ _).symm

end Virial.Hex.Tilt

namespace Virial.Hex.Tilt

private theorem inner_sq (x : Index) (b : Bool) (i j : Label) :
    dist (place (x,b,i)) (place (x,b,j)) ^ 2 =
      if i = j then 0 else if i.1 = j.1 then 3 / 2 else 1 := by
  have h : place (x,b,j) - place (x,b,i) =
      (1/129 : ℝ) • embed (body b x.1 j - body b x.1 i) := by
    simp only [place, add_sub_add_left_eq_sub, map_sub, smul_sub]
  rw [dist_comm, dist_eq_norm, h, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, norm_embed, within]
  split_ifs <;> norm_num

theorem bond_unit {u v : Site} (he : wiring.graph.Adj u v) :
    dist (place u) (place v) = 1 := by
  suffices h : dist (place u) (place v) ^ 2 = 1 by
    nlinarith only [h, dist_nonneg (x := place u) (y := place v)]
  rcases u with ⟨x, b, i⟩
  rcases v with ⟨y, c, j⟩
  change (x = y ∧ b = c ∧ i.1 ≠ j.1) ∨ (y,c,j) = wiring.mate (x,b,i) at he
  rcases he with ⟨rfl,rfl,h⟩ | e
  · rw [inner_sq, if_neg (show i ≠ j from fun e => h (congrArg Prod.fst e)), if_neg h]
  · rw [e]
    cases b
    · exact matching x i
    · rw [dist_comm]
      have h := matching (wiring.step true i x) i
      have hx : wiring.step false i (wiring.step true i x) = x := wiring.back true i x
      rw [hx] at h
      exact h

theorem lower {u v : Site} (hne : u ≠ v) (h : ¬ wiring.graph.Adj u v) :
    3 / 2 ≤ dist (place u) (place v) ^ 2 := by
  by_cases ha : Apart u v
  · exact le_trans (by norm_num) (interblock ha h)
  rcases u with ⟨x, b, i⟩
  rcases v with ⟨y, c, j⟩
  have e : x = y ∧ b = c := by simpa [Apart] using ha
  rcases e with ⟨rfl, rfl⟩
  have h₁ : i.1 = j.1 := by
    by_contra hh
    exact h (Or.inl ⟨rfl,rfl,hh⟩)
  have h₂ : i ≠ j := fun hh => hne (by rw [hh])
  rw [inner_sq, if_neg h₂, if_pos h₁]

private theorem closest_translate :
    dist (place ((0,0),false,true,0)) (place ((0,e₅),true,true,0)) ^ 2 = 3 := by
  let l : Label := (true,0)
  have h := metric (0,0) (0,e₅) false true l l
  have hh : H (center (0,e₅) true - center (0,0) false) = H (jump 0 l) := by decide +kernel
  have hv : V (center (0,e₅) true - center (0,0) false) =
      -((2 : ℕ) • V (jump 0 l)) := by decide +kernel
  rw [hh, hv, horizontal_correct] at h
  have ea : cost Y (-((2 : ℕ) • V (jump 0 l))) (V (body true 0 l - body false 0 l)) =
      4 + r ^ 2 := at_neighbor 0 l
  rw [ea] at h
  change dist (place ((0,0),false,l)) (place ((0,e₅),true,l)) ^ 2 = 3
  linarith only [h]

theorem exact_gaps :
    (∃ u v : Site, u ≠ v ∧ ¬ wiring.graph.Adj u v ∧
      dist (place u) (place v) ^ 2 = 3 / 2) ∧
    (∃ u v : Site, Apart u v ∧ ¬ wiring.graph.Adj u v ∧
      dist (place u) (place v) ^ 2 = 3) := by
  let u : Site := ((0,0), false, true, 0)
  let v : Site := ((0,0), false, true, 1)
  let w : Site := ((0,e₅), true, true, 0)
  have a : dist (place u) (place v) ^ 2 = 3 / 2 := by
    unfold u v
    rw [inner_sq, if_neg (by decide), if_pos rfl]
  have b : dist (place u) (place w) ^ 2 = 3 := closest_translate
  refine ⟨⟨u,v,by decide,?_,a⟩, ⟨u,w,Or.inr (by decide),?_,b⟩⟩
  · intro h
    rw [bond_unit h] at a
    norm_num at a
  · intro h
    rw [bond_unit h] at b
    norm_num at b

end Virial.Hex.Tilt

