import Virial.Sheared
import Virial.Primitive

/-!
# Primitive translation cells for both two-coset placements

Project directed unit bonds onto the base simplex vertex. The black to
white bond of that color is distinguished by its projection. Every
translation preserving the set of sites must preserve this direction.
-/

noncomputable section
open scoped InnerProductSpace

namespace Virial.Crystal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {q : Color n → E}

private theorem gram_range (hn : n = 3 ∨ n = 4) (hq : Gram q) (k i : Color n) :
    -1 < ⟪q k, q i⟫_ℝ ∧ ⟪q k, q i⟫_ℝ ≤ 1 := by
  rw [hq k i]
  rcases hn with rfl | rfl <;> split_ifs <;> norm_num

private theorem gram_cross (hq : Gram q) {k i : Color n} (h : k.1 ≠ i.1) :
    ⟪q k, q i⟫_ℝ = 0 := by
  have hki : k ≠ i := fun e => h (congrArg Prod.fst e)
  rw [hq k i, if_neg hki, if_neg h]

private theorem flip_ne (i : Color n) : i.1 ≠ (Shear.flip i).1 := by
  change i.1 ≠ !i.1
  cases i.1 <;> decide

private def reach (q : Color n → E) (α β : ℝ) (i : Color n) :=
  α • q i + β • q (Shear.flip i)

private theorem directed (hn : n = 3 ∨ n = 4) (hq : Gram q) {α β : ℝ}
    (hb : 0 ≤ β) (hlt : β < α) (k i : Color n) :
    -α < ⟪q k, reach q α β i⟫_ℝ ∧ (⟪q k, reach q α β i⟫_ℝ = α → i = k) := by
  have ha : 0 < α := hb.trans_lt hlt
  simp only [reach, inner_add_right, real_inner_smul_right]
  by_cases h : k.1 = i.1
  · have ht : k.1 ≠ (Shear.flip i).1 := by rw [h]; exact flip_ne i
    rw [gram_cross hq ht, mul_zero, add_zero]
    constructor
    · linarith only [mul_lt_mul_of_pos_left (gram_range hn hq k i).1 ha]
    · intro e
      by_contra hi
      have ho := hq.off (by omega : 1 < n) (Ne.symm hi)
      linarith only [e, ha, mul_nonpos_of_nonneg_of_nonpos ha.le ho]
  · rw [gram_cross hq h, mul_zero, zero_add]
    obtain ⟨hl, hu⟩ := gram_range hn hq k (Shear.flip i)
    constructor
    · linarith only [hlt, mul_le_mul_of_nonneg_left hl.le hb]
    · intro e
      exfalso
      linarith only [e, hlt, mul_le_mul_of_nonneg_left hu hb]

private def arm (q : Color n → E) (b : Bool) (i : Color n) : E :=
  if b then -(Shear.a • q i) else Shear.a • q i

private theorem internal_projection (hn : n = 3 ∨ n = 4) (hq : Gram q)
    (b : Bool) (k i j : Color n) (hij : i.1 ≠ j.1) :
    ⟪q k, arm q b j - arm q b i⟫_ℝ ≤ Shear.a := by
  have ha : 0 ≤ Shear.a := by unfold Shear.a; positivity
  have bound (t : Color n) :
      -Shear.a ≤ Shear.a * ⟪q k, q t⟫_ℝ ∧ Shear.a * ⟪q k, q t⟫_ℝ ≤ Shear.a := by
    obtain ⟨l,u⟩ := gram_range hn hq k t
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left l.le ha],
      by linarith only [mul_le_mul_of_nonneg_left u ha]⟩
  have hz : ⟪q k, q i⟫_ℝ = 0 ∨ ⟪q k, q j⟫_ℝ = 0 := by
    by_cases h : k.1 = i.1
    · exact Or.inr (gram_cross hq (by rw [h]; exact hij))
    · exact Or.inl (gram_cross hq h)
  cases b <;> simp only [arm, if_true, Bool.false_eq_true, if_false, inner_sub_right,
    inner_neg_right, real_inner_smul_right] <;> rcases hz with e | e <;> rw [e] <;>
    linarith only [(bound i).1, (bound i).2, (bound j).1, (bound j).2]

variable [NeZero n]

private theorem primitive_common (hn : n = 3 ∨ n = 4) (hq : Gram q)
    {p : Site q → E} {L : period q →+ E} {d m : ℕ} {g r : ℝ}
    (hr : Realization (graph q) p (Apart q) L d m g r)
    (S : E →ₗ[ℝ] E) (α β : ℝ) (hα : Shear.a < α) (hb : 0 ≤ β) (hlt : β < α)
    (hS : ∀ i, S (q i) = (α + 2 * Shear.a) • q i + β • q (Shear.flip i))
    (hL : ∀ t, L t = S t)
    (hP : ∀ x b i, p (x,b,i) = S (raw q (x,b,i)) + arm q b i) :
    Primitive p L := by
  have extBond (x : period q) (i : Color n) :
      p (x + delta q i, true, i) - p (x, false, i) = reach q α β i := by
    have he : raw q (x + delta q i, true, i) - raw q (x, false, i) = q i := by
      change (x : E) + (q i - q (base n)) + q (base n) - ((x : E) + 0) = q i
      abel
    have hd := congrArg S he
    rw [map_sub, hS i] at hd
    rw [hP, hP]
    simp only [arm, if_true, Bool.false_eq_true, if_false]
    calc
      _ = S (raw q (x + delta q i, true, i)) - S (raw q (x, false, i)) -
          (2 * Shear.a) • q i := by module
      _ = _ := by rw [hd]; unfold reach; module
  let k := base n
  have hd : ⟪q k, reach q α β k⟫_ℝ = α := by
    rw [reach, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      gram_cross hq (flip_ne k), real_inner_self_eq_norm_sq, hq.unit]
    ring
  refine primitive_of_edge hr (0, false, k) (0 + delta q k, true, k) (Or.inr rfl) ?_
  rintro ⟨x,b,i⟩ ⟨y,c,j⟩ had he
  rw [extBond] at he
  have hproj := (congrArg (fun v : E => ⟪q k, v⟫_ℝ) he).trans hd
  change (x = y ∧ b = c ∧ i.1 ≠ j.1) ∨ (y,c,j) = (wiring q).mate (x,b,i) at had
  rcases had with ⟨rfl,rfl,hij⟩ | hmate
  · have hdiff : p (x,b,j) - p (x,b,i) = arm q b j - arm q b i := by
      rw [hP, hP]
      simp only [raw, add_sub_add_left_eq_sub]
    change ⟪q k, p (x,b,j) - p (x,b,i)⟫_ℝ = α at hproj
    rw [hdiff] at hproj
    exact (hα.not_ge (hproj ▸ internal_projection hn hq b k i j hij)).elim
  · change ⟪q k, p (y,c,j) - p (x,b,i)⟫_ℝ = α at hproj
    rw [hmate] at hproj
    cases b
    · change ⟪q k, p (x + delta q i, true, i) - p (x, false, i)⟫_ℝ = α at hproj
      rw [extBond] at hproj
      have e := (directed hn hq hb hlt k i).2 hproj
      subst i
      refine ⟨x, ?_⟩
      rw [hP, hP, hL]
      simp [raw]
    · change ⟪q k, p (x - delta q i, false, i) - p (x, true, i)⟫_ℝ = α at hproj
      have hu := extBond (x - delta q i) i
      rw [sub_add_cancel] at hu
      have hl := (directed hn hq hb hlt k i).1
      rw [← hu, inner_sub_right] at hl
      rw [inner_sub_right] at hproj
      exfalso
      linarith only [hproj, hl]

variable [FiniteDimensional ℝ E]

/-- All translations of the radial point set come from the two-coset lattice. -/
theorem radial_primitive (hn : n = 3 ∨ n = 4) (hq : Gram q)
    (hs : Submodule.span ℝ (Set.range q) = ⊤)
    (hp : Submodule.span ℝ (period q : Set E) = ⊤) :
    Primitive (place q) (shifts q) := by
  refine primitive_common hn hq (radial hn hq hs hp)
    ((1 + Real.sqrt 2) • (LinearMap.id : E →ₗ[ℝ] E)) 1 0 ?_ (by norm_num) (by norm_num)
    ?_ (fun _ => rfl) (fun _ _ _ => rfl)
  · unfold Shear.a
    linarith only [two_bounds.2]
  · intro i
    change (1 + Real.sqrt 2) • q i = _
    unfold Shear.a
    module

/-- All translations of the sheared point set come from the sheared lattice. -/
theorem shear_primitive {J : E ≃ₗᵢ[ℝ] E} (hn : n = 3 ∨ n = 4) (hq : Gram q)
    (hs : Submodule.span ℝ (Set.range q) = ⊤)
    (hp : Submodule.span ℝ (period q : Set E) = ⊤)
    (hJ : ∀ i, J (q i) = q (Shear.flip i)) :
    Primitive (Shear.place q J) (Shear.shifts q J) := by
  have hs' : 0 < Shear.s :=
    div_pos (sub_pos.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))) (by norm_num)
  have ha : 0 < Shear.a := by unfold Shear.a; positivity
  refine primitive_common hn hq (Shear.realize hn hq hs hp hJ)
    (Shear.stretch J) (Shear.a + Shear.s) Shear.s (by linarith only [hs']) hs'.le
    (by linarith only [ha]) ?_ (fun _ => rfl) (fun _ _ _ => rfl)
  intro i
  change Shear.p • q i + Shear.s • J (q i) = _
  rw [hJ i]
  unfold Shear.p
  module

end Virial.Crystal
