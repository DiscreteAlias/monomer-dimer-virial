import Virial.RandomPairing

/-!
# A lower bound on the probability of simplicity

Impose the row constraints one at a time. A pairing violating the next
constraint can be repaired by swapping one of its stubs with any of at
least n r − 2 r² stubs. Each repaired permutation has at most r possible
predecessors. At n ≥ 4 r the previous count is therefore at most
exp (2 / n) times the repaired count, even if earlier constraints overlap.
-/

noncomputable section
open Finset Filter
open scoped Classical

namespace Virial.RandomMatching
namespace PairSwitch

private abbrev Stub (n r : ℕ) := Fin n × Fin r
private abbrev Test (n r : ℕ) := Fin n × Fin r × Fin r

variable {n r : ℕ}

private def obeys (p : Pairing n r) (k : Test n r) : Prop :=
  (p (k.1,k.2.1)).1 = (p (k.1,k.2.2)).1 → k.2.1 = k.2.2

private def legal (s : Finset (Test n r)) : Finset (Pairing n r) :=
  univ.filter (fun p => ∀ k ∈ s, obeys p k)

private theorem mem_legal {s : Finset (Test n r)} {p : Pairing n r} :
    p ∈ legal s ↔ ∀ k ∈ s, obeys p k := by
  simp only [legal, mem_filter, mem_univ, true_and]

/-- Swap the outputs at the two left stubs. -/
private def turn (p : Pairing n r) (b c : Stub n r) : Pairing n r :=
  (Equiv.swap b c).trans p

private theorem turn_left (p : Pairing n r) (b c : Stub n r) :
    turn p b c b = p c := by
  simp [turn]

private theorem turn_right (p : Pairing n r) (b c : Stub n r) :
    turn p b c c = p b := by
  simp [turn]

private theorem turn_other {p : Pairing n r} {b c d : Stub n r}
    (hb : d ≠ b) (hc : d ≠ c) : turn p b c d = p d := by
  change p (Equiv.swap b c d) = p d
  rw [Equiv.swap_apply_of_ne_of_ne hb hc]

private theorem turn_twice (p : Pairing n r) (b c : Stub n r) :
    turn (turn p b c) b c = p := by
  apply Equiv.ext
  intro d
  by_cases hd : d = b
  · rw [hd, turn_left, turn_right]
  by_cases hd' : d = c
  · rw [hd', turn_right, turn_left]
  rw [turn_other hd hd', turn_other hd hd']

private theorem turn_inj (p : Pairing n r) (b : Stub n r) :
    Function.Injective (turn p b) := by
  intro c d h
  apply p.injective
  rw [← turn_left p b c, h, turn_left]

/-- The first set forbids images from the row of b. The second forbids
rows already using the right vertex of p b. -/
private def forbidden (p : Pairing n r) (b : Stub n r) : Finset (Stub n r) :=
  univ.image (fun z : Fin r × Fin r => p.symm ((p (b.1,z.1)).1,z.2)) ∪
  univ.image (fun z : Fin r × Fin r => ((p.symm ((p b).1,z.1)).1,z.2))

private def spares (p : Pairing n r) (b : Stub n r) : Finset (Stub n r) :=
  univ \ forbidden p b

private theorem spares_card (p : Pairing n r) (b : Stub n r) :
    n*r - 2*(r*r) ≤ (spares p b).card := by
  have h : (forbidden p b).card ≤ 2*(r*r) := by
    unfold forbidden
    rw [two_mul]
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact card_image_le.trans (by rw [card_univ, Fintype.card_prod, Fintype.card_fin])
    · exact card_image_le.trans (by rw [card_univ, Fintype.card_prod, Fintype.card_fin])
  have hs := card_sdiff_add_card_eq_card (subset_univ (forbidden p b))
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hs
  unfold spares
  omega

private theorem spares_spec {p : Pairing n r} {b c : Stub n r} (hc : c ∈ spares p b) :
    (∀ i, (p (b.1,i)).1 ≠ (p c).1) ∧
    (∀ i, (p (c.1,i)).1 ≠ (p b).1) ∧ b.1 ≠ c.1 := by
  unfold spares forbidden at hc
  have h := (mem_sdiff.mp hc).2
  have h₁ : ∀ i, (p (b.1,i)).1 ≠ (p c).1 := by
    intro i hi
    apply h
    refine mem_union.mpr (Or.inl (mem_image.mpr ⟨(i,(p c).2), mem_univ _, ?_⟩))
    change p.symm ((p (b.1,i)).1,(p c).2) = c
    rw [hi]
    exact p.symm_apply_apply c
  have h₂ : ∀ i, (p (c.1,i)).1 ≠ (p b).1 := by
    intro i hi
    apply h
    refine mem_union.mpr (Or.inr (mem_image.mpr ⟨((p (c.1,i)).2,c.2), mem_univ _, ?_⟩))
    change ((p.symm ((p b).1,(p (c.1,i)).2)).1,c.2) = c
    rw [← hi]
    change ((p.symm (p (c.1,i))).1,c.2) = c
    rw [Equiv.symm_apply_apply]
  refine ⟨h₁,h₂,?_⟩
  intro he
  apply h₁ c.2
  rw [he]

/-- Every collision remaining after the swap avoids both moved stubs. -/
private theorem untouched {p : Pairing n r} {b c a d : Stub n r} (hc : c ∈ spares p b)
    (hx : a.1 = d.1) (had : a ≠ d)
    (he : (turn p b c a).1 = (turn p b c d).1) : a ≠ b ∧ a ≠ c := by
  obtain ⟨h₁,h₂,hbc⟩ := spares_spec hc
  constructor
  · intro ha
    subst a
    have hd : d ≠ c := fun e => hbc (hx.trans (congrArg Prod.fst e))
    rw [turn_left, turn_other had.symm hd] at he
    apply h₁ d.2
    rw [hx]
    exact he.symm
  · intro ha
    subst a
    have hd : d ≠ b := fun e => hbc (hx.trans (congrArg Prod.fst e)).symm
    rw [turn_right, turn_other hd had.symm] at he
    apply h₂ d.2
    rw [hx]
    exact he.symm

private theorem turn_legal {s : Finset (Test n r)} {k : Test n r} {p : Pairing n r}
    {c : Stub n r} (hp : p ∈ legal s) (hc : c ∈ spares p (k.1,k.2.2)) :
    turn p (k.1,k.2.2) c ∈ legal (insert k s) := by
  apply mem_legal.mpr
  intro t ht he
  by_contra hne
  let a := (t.1,t.2.1)
  let d := (t.1,t.2.2)
  have had : a ≠ d := fun e => hne (congrArg Prod.snd e)
  have ha := untouched (a := a) (d := d) hc rfl had he
  have hd := untouched (a := d) (d := a) hc rfl had.symm he.symm
  rcases mem_insert.mp ht with htk | hts
  · apply hd.1
    change (t.1,t.2.2) = (k.1,k.2.2)
    rw [htk]
  · apply hne
    apply mem_legal.mp hp t hts
    rw [turn_other ha.1 ha.2, turn_other hd.1 hd.2] at he
    exact he

private theorem legal_subset (s : Finset (Test n r)) (k : Test n r) :
    legal (insert k s) ⊆ legal s := by
  intro p hp
  exact mem_legal.mpr fun t ht => mem_legal.mp hp t (mem_insert_of_mem ht)

/-- Count the switching relation in both directions. A predecessor is recovered
from the repaired permutation and the second coordinate of the old output. -/
private theorem count_switches (s : Finset (Test n r)) (k : Test n r) :
    (legal s \ legal (insert k s)).card * (n*r - 2*(r*r)) ≤
      (legal (insert k s)).card * r := by
  let a := (k.1,k.2.1)
  let b := (k.1,k.2.2)
  apply Finset.card_mul_le_card_mul
    (fun p q : Pairing n r => ∃ c ∈ spares p b, turn p b c = q)
  · intro p hp
    refine (spares_card p b).trans ?_
    rw [← card_image_of_injective _ (turn_inj p b)]
    apply card_le_card
    intro q hq
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hq
    change turn p b c ∈ (legal (insert k s)).filter
      (fun q => ∃ d ∈ spares p b, turn p b d = q)
    exact mem_filter.mpr ⟨turn_legal (k := k) (mem_sdiff.mp hp).1 hc, c, hc, rfl⟩
  · intro q _
    let f : Fin r → Pairing n r := fun i => turn q b (q.symm ((q a).1,i))
    have hcard : (univ.image f).card ≤ r :=
      card_image_le.trans (by rw [card_univ, Fintype.card_fin])
    refine le_trans ?_ hcard
    apply card_le_card
    intro p hp
    change p ∈ (legal s \ legal (insert k s)).filter
      (fun p => ∃ c ∈ spares p b, turn p b c = q) at hp
    obtain ⟨hp',c,hc,he⟩ := mem_filter.mp hp
    have hbad : ¬ obeys p k := by
      intro hk
      apply (mem_sdiff.mp hp').2
      apply mem_legal.mpr
      intro t ht
      rcases mem_insert.mp ht with htk | hts
      · rw [htk]
        exact hk
      · exact mem_legal.mp (mem_sdiff.mp hp').1 t hts
    have hab : a ≠ b := fun e => hbad (fun _ => congrArg Prod.snd e)
    have hrow : (p a).1 = (p b).1 := by
      by_contra h
      exact hbad (fun h' => (h h').elim)
    have hac : a ≠ c := by
      intro e
      have h₁ := congrArg Prod.fst e
      exact (spares_spec hc).2.2 h₁
    have hqa : q a = p a := by rw [← he, turn_other hab hac]
    have hqc : q c = p b := by rw [← he, turn_right]
    have hc' : q.symm ((q a).1,(p b).2) = c := by
      rw [hqa, hrow]
      change q.symm (p b) = c
      rw [← hqc, Equiv.symm_apply_apply]
    refine mem_image.mpr ⟨(p b).2, mem_univ _, ?_⟩
    change turn q b (q.symm ((q a).1,(p b).2)) = p
    rw [hc', ← he, turn_twice]

private theorem one_step (hr : 0 < r) (hn : 4*r ≤ n) (s : Finset (Test n r))
    (k : Test n r) :
    ((legal s).card : ℝ) ≤ Real.exp (2 / (n : ℝ)) * (legal (insert k s)).card := by
  let S := legal s
  let G := legal (insert k s)
  have h₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hhalf : n*r ≤ 2 * (n*r - 2*(r*r)) := by
    have h := Nat.mul_le_mul_right r hn
    rw [Nat.mul_assoc] at h
    omega
  have hnat : (S \ G).card * n ≤ G.card * 2 := by
    apply le_of_mul_le_mul_right _ hr
    calc
      _ = (S \ G).card * (n*r) := Nat.mul_assoc _ _ _
      _ ≤ (S \ G).card * (2 * (n*r - 2*(r*r))) := Nat.mul_le_mul_left _ hhalf
      _ = 2 * ((S \ G).card * (n*r - 2*(r*r))) := by ring
      _ ≤ 2 * (G.card * r) := Nat.mul_le_mul_left 2 (count_switches s k)
      _ = _ := by ring
  have hreal : ((S \ G).card : ℝ) ≤ 2 / (n : ℝ) * G.card := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h₀, mul_comm (2 : ℝ)]
    exact_mod_cast hnat
  have hsplit : (S \ G).card + G.card = S.card :=
    card_sdiff_add_card_eq_card (legal_subset s k)
  change (S.card : ℝ) ≤ Real.exp (2 / (n : ℝ)) * G.card
  rw [← hsplit, Nat.cast_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (2 / (n : ℝ))) (Nat.cast_nonneg G.card))
  rw [add_mul, one_mul]
  exact add_le_add hreal le_rfl

private theorem all_steps (hr : 0 < r) (hn : 4*r ≤ n) (s : Finset (Test n r)) :
    (Fintype.card (Pairing n r) : ℝ) ≤
      Real.exp (2 / (n : ℝ)) ^ s.card * (legal s).card := by
  induction s using Finset.induction_on with
  | empty =>
    have h : legal (∅ : Finset (Test n r)) = univ := by ext p; simp [mem_legal]
    rw [h, card_univ, card_empty, pow_zero, one_mul]
  | @insert k s hk ih =>
    rw [card_insert_of_notMem hk, pow_succ, mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (one_step hr hn s k)
      (pow_nonneg (Real.exp_pos _).le _))

private theorem legal_univ (n r : ℕ) :
    legal (univ : Finset (Test n r)) = eventSet univ (SimplePair (n := n) (r := r)) := by
  ext p
  rw [mem_legal, mem_eventSet, and_iff_right (mem_univ _)]
  constructor
  · intro hp x i j hij
    exact hp (x,i,j) (mem_univ _) hij
  · intro hp k _
    exact fun h => hp k.1 h

/-- A finite-size estimate for an unconditioned uniform stub permutation. -/
theorem simplicity_exp_bound (hr : 0 < r) (hn : 4*r ≤ n) :
    Real.exp (-(2 * (r : ℝ)^2)) ≤ pairingFraction n r SimplePair := by
  have h := all_steps hr hn (univ : Finset (Test n r))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : Real.exp (2 / (n : ℝ)) ^ (univ : Finset (Test n r)).card =
      Real.exp (2 * (r : ℝ)^2) := by
    rw [← Real.exp_nat_mul, card_univ]
    simp only [Test, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    congr 1
    field_simp
  rw [legal_univ, he] at h
  have hf : 0 < (Fintype.card (Pairing n r) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩)
  unfold pairingFraction
  rw [le_div_iff₀ hf]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end PairSwitch

/-- Simplicity has probability bounded below uniformly for every fixed positive degree. -/
theorem simplicity_floor {r : ℕ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ pairingFraction n r SimplePair := by
  refine ⟨Real.exp (-(2 * (r : ℝ)^2)), Real.exp_pos _, ?_⟩
  filter_upwards [eventually_ge_atTop (4*r)] with n hn
  exact PairSwitch.simplicity_exp_bound hr hn

end Virial.RandomMatching
