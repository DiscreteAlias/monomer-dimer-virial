import Virial.Attainment
import Virial.Periodic

/-!
# The sheared placement of the two-coset network

Here s = sin(π/12), a = 1/√2, and p = √2 + cos(π/12). J exchanges
corresponding vertices of the two simplices. The lower stretch bound
requires only that J is a linear isometry.
-/

noncomputable section

namespace Virial.Crystal.Shear

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def flip (i : Color n) : Color n := (!i.1,i.2)

def s : ℝ := (Real.sqrt 6 - Real.sqrt 2) / 4
def a : ℝ := Real.sqrt 2 / 2
def p : ℝ := 3 * a + s

def stretch (J : E ≃ₗᵢ[ℝ] E) : E →ₗ[ℝ] E where
  toFun x := p • x + s • J x
  map_add' := by intros; rw [map_add, smul_add, smul_add]; abel
  map_smul' := by
    intro c x
    change p • (c • x) + s • J (c • x) = c • (p • x + s • J x)
    rw [map_smul]
    module

def place [NeZero n] (q : Color n → E) (J : E ≃ₗᵢ[ℝ] E) (u : Site q) : E :=
  stretch J (raw q u) + if u.2.1 then -(a • q u.2.2) else a • q u.2.2

theorem expansion (J : E ≃ₗᵢ[ℝ] E) (x : E) : 3 * a * ‖x‖ ≤ ‖stretch J x‖ := by
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (by norm_num))) (by norm_num)
  have ha : 0 < a := by unfold a; positivity
  have hp : 0 ≤ p := by unfold p; positivity
  have h := norm_sub_le (stretch J x) (s • J x)
  rw [show stretch J x - s • J x = p • x from add_sub_cancel_right _ _,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs,
    abs_of_nonneg hp, LinearIsometryEquiv.norm_map] at h
  unfold p at h
  linarith only [h]

end Virial.Crystal.Shear

namespace Virial.Crystal.Shear

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q : Color n → E}

def shifts (q : Color n → E) (J : E ≃ₗᵢ[ℝ] E) : period q →+ E :=
  (stretch J).toAddMonoidHom.comp (period q).subtype

theorem bijective_stretch [FiniteDimensional ℝ E] (J : E ≃ₗᵢ[ℝ] E) :
    Function.Bijective (stretch J) := by
  have h : Function.Injective (stretch J) := by
    intro x y e
    by_contra ne
    have hz := expansion J (x - y)
    rw [map_sub, e, sub_self, norm_zero] at hz
    have ha : 0 < a := by unfold a; positivity
    exact (mul_pos (by positivity : 0 < 3 * a) (norm_pos_iff.mpr (sub_ne_zero.mpr ne))).not_ge hz
  exact ⟨h, LinearMap.surjective_of_injective h⟩

theorem cell [NeZero n] [FiniteDimensional ℝ E]
    (hn : n = 3 ∨ n = 4) (hq : Gram q) (J : E ≃ₗᵢ[ℝ] E)
    (hp : Submodule.span ℝ (period q : Set E) = ⊤) :
    Cell (place q J) (shifts q J) (4 * n) := by
  apply Cell.make (Equiv.refl ((period q) × Bool × Color n))
  · simp [Color]; ring
  · rintro t ⟨b,i⟩
    change place q J (t, b, i) = stretch J t + place q J (0, b, i)
    simp [place, raw, add_assoc]
  · have e : Set.range (shifts q J) = stretch J '' (period q : Set E) := by
      ext x
      exact ⟨fun ⟨t, h⟩ => ⟨t, t.property, h⟩, fun ⟨t, ht, h⟩ => ⟨⟨t, ht⟩, h⟩⟩
    rw [e, ← Submodule.map_span, hp, Submodule.map_top,
      LinearMap.range_eq_top.mpr (bijective_stretch J).2]
  · intro t ht
    have b := period_gap hn hq t.property (fun h => ht (Subtype.ext h))
    have ht' : 1 ≤ ‖(t : E)‖ := by nlinarith only [b, norm_nonneg (t : E)]
    have h₁ : 1 ≤ 3 * a := by unfold a; linarith only [two_bounds.1]
    have h₂ := (one_le_mul_of_one_le_of_one_le h₁ ht').trans (expansion J t)
    change 1 / 2 ≤ ‖stretch J t‖ ^ 2
    nlinarith only [h₂]

end Virial.Crystal.Shear

