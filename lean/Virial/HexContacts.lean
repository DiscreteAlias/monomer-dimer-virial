import Virial.HexFiber
import Virial.HexNorm
import Virial.HexSpace

/-!
# All-translates contact test for the twisted lift

Squared distances below are doubled until the final transfer to Euclidean
space. The bound for large horizontal displacements is integral. Applying
the parallelogram identity to the offsets avoids square-root estimates.
-/

noncomputable section

namespace Virial.Hex

def place (u : Site) : Space := embed (point u)

def Apart (u v : Site) : Prop := u.1 ≠ v.1 ∨ u.2.1 ≠ v.2.1

private def port (b : Bool) (i : Label) : Triple :=
  if b then -offset i else offset i

private def hor (z : Triple) : ℤ := sq z.1 + sq z.2.1

private theorem point_eq (x : Index) (b : Bool) (i : Label) :
    point (x, b, i) = stretch (center x b) + port b i := by
  change stretch (lattice x.2) + (stretch (rep b x.1) + port b i) =
    stretch (lattice x.2 + rep b x.1) + port b i
  rw [map_add, add_assoc]

private theorem port_zero (b : Bool) (i : Label) : (port b i).2.2 = 0 := by
  rcases i with ⟨a,j⟩
  cases b <;> cases a <;> simp [port, offset]

private theorem metric (x y : Index) (b c : Bool) (i j : Label) :
    energy (point (y,c,j) - point (x,b,i)) =
      hor (stretch (center y c - center x b) + (port c j - port b i)) +
      sq ((center y c).2.2 - (center x b).2.2) := by
  rw [point_eq, point_eq, add_sub_add_comm, ← map_sub]
  unfold energy hor
  congr 1
  change sq (((center y c).2.2 - (center x b).2.2) +
    ((port c j).2.2 - (port b i).2.2)) = _
  rw [port_zero, port_zero, sub_zero, add_zero]

private theorem quad (a t : Plane) :
    9 * sq a ≤ 2 * sq (3 • a + t) + 2 * sq t := by
  have h := sq_nonneg_hex (3 • a + 2 • t)
  simp [Hex.sq, nsmul_eq_mul] at h ⊢
  <;> linarith only [h]

private theorem far_horizontal (z t : Triple) :
    9 * hor z ≤ 2 * hor (stretch z + t) + 2 * hor t := by
  change 9 * (sq z.1 + sq z.2.1) ≤
    2 * (sq (3 • z.1 + t.1) + sq (3 • z.2.1 + t.2)) + 2 * (sq t.1 + sq t.2.1)
  linarith only [quad z.1 t.1, quad z.2.1 t.2.1]

set_option maxHeartbeats 1600000 in
private theorem port_bound :
    ∀ (b c p r : Bool) (s t : Phase),
      hor (port c (r,t) - port b (p,s)) ≤ 4 := by
  decide +kernel

private theorem far (x y : Index) (b c : Bool) (i j : Label)
    (h : 2 ≤ hor (center y c - center x b)) :
    5 ≤ energy (point (y,c,j) - point (x,b,i)) := by
  rw [metric]
  have hp : hor (port c j - port b i) ≤ 4 := port_bound b c i.1 j.1 i.2 j.2
  have hf := far_horizontal (center y c - center x b) (port c j - port b i)
  have hz := sq_nonneg_hex ((center y c).2.2 - (center x b).2.2)
  omega

private theorem same_fiber (x y : Index) (b c : Bool) (i j : Label)
    (h : hor (center y c - center x b) = 0) (ha : Apart (x,b,i) (y,c,j)) :
    5 ≤ energy (point (y,c,j) - point (x,b,i)) := by
  have h₀ (a d : Plane) (e : sq a + sq d = 0) : a = 0 := by
    by_contra hn
    have hp := sq_pos a hn
    have hd := sq_nonneg_hex d
    omega
  change sq ((center y c).1 - (center x b).1) +
    sq ((center y c).2.1 - (center x b).2.1) = 0 at h
  obtain ⟨rfl, rfl | ⟨u, hu, hv⟩⟩ := fiber x y b c
    (sub_eq_zero.mp (h₀ _ _ h)) (sub_eq_zero.mp (h₀ _ _ ((add_comm _ _).trans h)))
  · exact (ha.elim (fun e => e rfl) (fun e => e rfl)).elim
  rw [metric, hv]
  have hs : sq (3 • u) = 9 * sq u := by simp [Hex.sq, nsmul_eq_mul]; ring
  have nn (z : Triple) : 0 ≤ hor z :=
    add_nonneg (sq_nonneg_hex _) (sq_nonneg_hex _)
  apply le_add_of_nonneg_of_le (nn _)
  rw [hs]
  linarith only [sq_pos u hu]

private theorem jump_projection (k : Phase) (i : Label) :
    (jump k i).1 = (offset i).1 ∧ (jump k i).2.1 = (offset i).2.1 := by
  rcases i with ⟨p,s⟩
  cases p <;> exact ⟨rfl, rfl⟩

private def acrossSq (l i j : Label) : ℤ :=
  hor (stretch (offset l) + (port true j - port false i))

set_option maxHeartbeats 3000000 in
private theorem across_table :
    ∀ (p r t : Bool) (k a d : Phase), 5 ≤ acrossSq (p,k) (r,a) (t,d) ∨
      ((r,a) = (p,k) ∧ (t,d) = (p,k) ∧ acrossSq (p,k) (r,a) (t,d) = 1) := by
  decide +kernel

private theorem positive (x y : Index) (b c : Bool) (i j l : Label)
    (h : (center y c).1 - (center x b).1 = (offset l).1)
    (g : (center y c).2.1 - (center x b).2.1 = (offset l).2.1)
    (he : ¬ wiring.graph.Adj (x,b,i) (y,c,j)) :
    5 ≤ energy (point (y,c,j) - point (x,b,i)) := by
  obtain ⟨rfl,rfl⟩ := orient x y b c l h g
  rw [metric]
  have hh : hor (stretch (center y true - center x false) + (port true j - port false i)) =
      acrossSq l i j := by
    simp only [acrossSq, hor, stretch, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, h, g]
  rw [hh]
  rcases across_table l.1 i.1 j.1 l.2 i.2 j.2 with hf | ⟨hi,hj,hs⟩
  · exact le_add_of_le_of_nonneg hf (sq_nonneg_hex _)
  change i = l at hi
  change j = l at hj
  change acrossSq l i j = 1 at hs
  rw [hs]
  subst i
  subst j
  let w := wiring.step false l x
  have e : center w true = center x false + jump x.1 l := jump_eq x l
  have ha : (center y true).1 = (center w true).1 := by
    rw [e, Prod.fst_add, (jump_projection _ _).1, ← h]; abel
  have hb : (center y true).2.1 = (center w true).2.1 := by
    rw [e, Prod.snd_add, Prod.fst_add, (jump_projection _ _).2, ← g]; abel
  rcases (fiber w y true true ha hb).2 with hwy | ⟨u, hu, heq⟩
  · exact (he (Or.inr (show (y,true,l) = (w,true,l) from by rw [hwy]))).elim
  · rw [e, Prod.snd_add, Prod.snd_add] at heq
    have hv : (center y true).2.2 - (center x false).2.2 = (jump x.1 l).2.2 + 3 • u := by
      rw [← heq]; abel
    rw [hv]
    linarith only [vertical x.1 l u hu]

end Virial.Hex

namespace Virial.Hex

private theorem to_sq (u v : Site) :
    dist (place u) (place v) ^ 2 = (energy (point v - point u) : ℝ) / 2 := by
  rw [dist_comm]
  exact dist_sq _ _

private theorem from_five {u v : Site} (h : 5 ≤ energy (point v - point u)) :
    5 / 2 ≤ dist (place u) (place v) ^ 2 := by
  rw [to_sq]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem interblock {u v : Site} (ha : Apart u v) (he : ¬ wiring.graph.Adj u v) :
    5 / 2 ≤ dist (place u) (place v) ^ 2 := by
  rcases u with ⟨x, b, i⟩
  rcases v with ⟨y, c, j⟩
  let z := center y c - center x b
  have nn : 0 ≤ hor z := add_nonneg (sq_nonneg_hex _) (sq_nonneg_hex _)
  by_cases hf : 2 ≤ hor z
  · exact from_five (far x y b c i j hf)
  by_cases h : hor z = 0
  · exact from_five (same_fiber x y b c i j h ha)
  have hu : hor z = 1 := by omega
  obtain ⟨l, ⟨hp,hq⟩ | ⟨hp,hq⟩⟩ := unit_horizontal z.1 z.2.1 hu
  · exact from_five (positive x y b c i j l hp hq he)
  · rw [dist_comm]
    apply from_five
    apply positive y x c b j i l _ _ (fun e => he e.symm)
    · rw [← hp]; exact (neg_sub _ _).symm
    · rw [← hq]; exact (neg_sub _ _).symm

private theorem inner_table :
    ∀ (b p r : Bool) (s t : Phase), energy (port b (r,t) - port b (p,s)) =
      if p = r then (if s = t then 0 else 3) else 2 := by
  decide +kernel

private theorem inner_sq (x : Index) (b : Bool) (i j : Label) :
    dist (place (x,b,i)) (place (x,b,j)) ^ 2 =
    ((if i.1 = j.1 then (if i.2 = j.2 then 0 else 3) else 2 : ℤ) : ℝ) / 2 := by
  rw [to_sq, point_eq, point_eq, add_sub_add_left_eq_sub]
  rcases i with ⟨p,s⟩
  rcases j with ⟨r,t⟩
  rw [inner_table]

private theorem external_table :
    ∀ (k : Phase) (p : Bool) (s : Phase), energy
      (stretch (jump k (p,s)) + (port true (p,s) - port false (p,s))) = 2 := by
  decide +kernel

private theorem matching (x : Index) (i : Label) :
    dist (place (x,false,i)) (place (wiring.step false i x,true,i)) ^ 2 = 1 := by
  rw [to_sq, point_eq, point_eq, add_sub_add_comm, ← map_sub, jump_eq,
    add_sub_cancel_left]
  rcases i with ⟨p,s⟩
  rw [external_table]
  norm_num

theorem bond_unit {u v : Site} (he : wiring.graph.Adj u v) :
    dist (place u) (place v) = 1 := by
  suffices h : dist (place u) (place v) ^ 2 = 1 by
    nlinarith only [h, dist_nonneg (x := place u) (y := place v)]
  rcases u with ⟨x, b, i⟩
  rcases v with ⟨y, c, j⟩
  change (x = y ∧ b = c ∧ i.1 ≠ j.1) ∨ (y,c,j) = wiring.mate (x,b,i) at he
  rcases he with ⟨rfl,rfl,h⟩ | e
  · rw [inner_sq, if_neg h]
    norm_num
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
  have h₂ : i.2 ≠ j.2 := fun hh => hne (by rw [show i = j from Prod.ext h₁ hh])
  rw [inner_sq, if_pos h₁, if_neg h₂]
  norm_num

theorem exact_gaps :
    (∃ u v : Site, u ≠ v ∧ ¬ wiring.graph.Adj u v ∧
      dist (place u) (place v) ^ 2 = 3 / 2) ∧
    (∃ u v : Site, Apart u v ∧ ¬ wiring.graph.Adj u v ∧
      dist (place u) (place v) ^ 2 = 5 / 2) := by
  let u : Site := ((0,0), false, true, 0)
  let v : Site := ((0,0), false, true, 1)
  let w : Site := ((0,e₅), true, true, 0)
  have a : dist (place u) (place v) ^ 2 = 3 / 2 := by
    rw [to_sq, show energy (point v - point u) = 3 by decide +kernel]
    norm_num
  have b : dist (place u) (place w) ^ 2 = 5 / 2 := by
    rw [to_sq, show energy (point w - point u) = 5 by decide +kernel]
    norm_num
  refine ⟨⟨u,v,by decide,?_,a⟩, ⟨u,w,Or.inr (by decide),?_,b⟩⟩
  · intro h
    rw [bond_unit h] at a
    norm_num at a
  · intro h
    rw [bond_unit h] at b
    norm_num at b

end Virial.Hex
