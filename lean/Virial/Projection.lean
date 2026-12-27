import Virial.Slots
import Virial.Transfer
import Virial.Symmetry

/-! Edge-rooted maps from the infinite graphs to the finite walk spaces.
Each starting edge may be sent to any prescribed label. No injectivity
on vertices is needed for upper bounds. -/
noncomputable section
namespace Virial.Certificate
open Crystal FirstReturn
open scoped InnerProductSpace

variable {X : Type*} {n : ℕ} (w : Wiring X n) (c : Code n)

def Covers : Prop :=
  ∀ (z : Center X) (a d : Color n),
    ∃ (f : Center X → Vertex c) (σ : Equiv.Perm (Color n)),
      f z = source c ∧ σ a = d ∧
      (∀ x i, f (cross w x i) = jump c (f x) (σ i)) ∧
      ∀ i j, (σ i).1 = (σ j).1 ↔ i.1 = j.1

theorem residue {N : ℕ} [NeZero N] (j : ℤ) :
    (((j % N).toNat : ℕ) : ZMod N) = (j : ZMod N) := by
  have h : 0 ≤ j % N := Int.emod_nonneg _ (by exact_mod_cast NeZero.ne N)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h, ZMod.intCast_mod]

theorem project [NeZero c.slots] (weight : State → Color n → ℤ)
    (off : ∀ s i, c.offset s i = (weight s i % c.slots).toNat)
    (z : Center X) (a d : Color n) (σ : Equiv.Perm (Color n))
    (hd : σ a = d) (hp : ∀ i j, (σ i).1 = (σ j).1 ↔ i.1 = j.1)
    (S : Center X → State) (L : Center X → ℤ)
    (hz : S z = start) (hn : ∀ x i, S (cross w x i) = c.next (S x) (σ i))
    (hl : ∀ x i, L (cross w x i) = L x + weight (S x) (σ i)) :
    ∃ (f : Center X → Vertex c) (τ : Equiv.Perm (Color n)),
      f z = source c ∧ τ a = d ∧
      (∀ x i, f (cross w x i) = jump c (f x) (τ i)) ∧
      ∀ i j, (τ i).1 = (τ j).1 ↔ i.1 = j.1 := by
  refine ⟨fun x => (S x, (L z : ZMod c.slots) - L x), σ, ?_, hd, ?_, hp⟩
  · simp [hz, source]
  intro x i
  simp only [jump, hn, hl, off, residue, Int.cast_add, sub_add_eq_sub_sub]

def coeff (i j : Color n) : ℝ :=
  if i = j then 1 else if i.1 = j.1 then -1 / ((n : ℝ) - 1) else 0

def Represents (u : Color n → ℤ) : Prop :=
  ∀ i, (((n : ℝ)-1)/n) * (∑ j, (u j : ℝ) * coeff i j) = u i

set_option maxHeartbeats 1600000 in
theorem represents_four : Represents f4 := by
  rintro ⟨b,j⟩
  cases b <;> fin_cases j <;>
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ, coeff, f4, tri] <;>
    simp +decide <;> norm_num

set_option maxHeartbeats 1600000 in
theorem represents_five : Represents f5 := by
  rintro ⟨b,j⟩
  cases b <;> fin_cases j <;>
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ, coeff, f5, tet] <;>
    simp +decide <;> norm_num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NeZero n]
  {q : Color n → E}

theorem simplex_map [NeZero c.slots] (u : Color n → ℤ) (hu : Represents u)
    (off : ∀ s i, c.offset s i = (signed s.1 (u i) % c.slots).toNat)
    (next : ∀ s i, c.next s i = (!s.1,s.2)) (hq : Gram q) : Covers (wiring q) c := by
  intro z a d
  obtain ⟨σ,hp,hd⟩ := color_perm a d
  let F (x : E) : ℝ := (((n : ℝ)-1)/n) * (∑ j, (u j : ℝ) * ⟪x, q (σ.symm j)⟫_ℝ)
  have hF (i : Color n) : F (q i) = u (σ i) := by
    have h (j : Color n) : ⟪q i, q (σ.symm j)⟫_ℝ = coeff (σ i) j := by
      have he : i = σ.symm j ↔ σ i = j := by rw [← σ.injective.eq_iff, σ.apply_symm_apply]
      have hb : i.1 = (σ.symm j).1 ↔ (σ i).1 = j.1 := by rw [← hp, σ.apply_symm_apply]
      rw [hq i (σ.symm j)]
      simp only [he, hb, coeff]
    unfold F
    simp_rw [h]
    exact hu (σ i)
  have ha (x y : E) : F (x + y) = F x + F y := by
    simp [F, inner_add_left, mul_add, Finset.sum_add_distrib]
  have hb (x y : E) : F (x - y) = F x - F y := by
    simp [F, inner_sub_left, mul_sub, Finset.sum_sub_distrib]
  let S (x : Center (period q)) : State := (x.2 != z.2,0)
  let R (x : Center (period q)) : E := (x.1 : E) + if x.2 then q (base n) else 0
  let L (x : Center (period q)) : ℤ := ⌊if z.2 then -F (R x) else F (R x)⌋
  apply project (wiring q) c (fun s i => signed s.1 (u i)) off z a d σ hd hp S L
  · simp [S, start]
  · rintro ⟨x,b⟩ i
    rw [next]
    cases b <;> cases h : z.2 <;> simp [S, cross, h]
  rintro ⟨x,b⟩ i
  have hr : R (cross (wiring q) (x,b) i) =
      if b then R (x,b) - q i else R (x,b) + q i := by
    cases b <;> simp [cross, R, wiring, delta] <;> abel
  simp only [L, hr, S]
  have sub (r : ℝ) (k : ℤ) : ⌊r - k⌋ = ⌊r⌋ + -k := by
    rw [sub_eq_add_neg, ← Int.cast_neg, Int.floor_add_intCast]
  cases b <;> cases hz : z.2 <;> simp only [Bool.false_eq_true, if_false, if_true,
    ha, hb, hF, signed, Bool.bne_false, Bool.bne_true, Bool.not_true, Bool.not_false]
  all_goals
    first
    | exact Int.floor_add_intCast _ _
    | exact sub _ _
    | rw [show ∀ (r t : ℝ), -(r+t) = -r-t by intros; ring, sub]
    | rw [show ∀ (r t : ℝ), -(r-t) = -r+t by intros; ring, Int.floor_add_intCast]

theorem four_map {q : Color 3 → E} (hq : Gram q) : Covers (wiring q) four :=
  simplex_map four f4 represents_four (fun _ _ => rfl) (fun _ _ => rfl) hq

theorem five_map {q : Color 4 → E} (hq : Gram q) : Covers (wiring q) five :=
  simplex_map five f5 represents_five (fun _ _ => rfl) (fun _ _ => rfl) hq

end Virial.Certificate
