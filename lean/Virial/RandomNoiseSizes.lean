import Virial.RandomNoiseExposure

/-! Linear classes persist on accurate masks. Missing types remain absent. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r d : ℕ} {u v : Stub n r → Fin d} {a A z : ℝ}
  {p σ : Pairing n r} {D : EdgeSet n r}

theorem pop_balance (h : ∀ x, v (p x) = u x) (i : Fin d) : pop u i = pop v i := by
  have he : (univ.filter fun x => u x = i).image p = univ.filter fun x => v x = i := by
    ext y
    obtain ⟨x,rfl⟩ := p.surjective y
    simp [p.injective.eq_iff,h]
  unfold pop
  rw [← he,card_image_of_injective _ p.injective]

theorem pop_mark_zero (u : Stub n r → Fin d) (σ : Pairing n r) (D : EdgeSet n r) :
    pop (markLabel u σ D) 0 = D.card := by
  have he : (univ.filter fun x => markLabel u σ D x = 0).image σ = D := by
    ext y
    obtain ⟨x,rfl⟩ := σ.surjective y
    by_cases hx : σ x ∈ D <;> simp [σ.injective.eq_iff,markLabel,zero_ne_next,hx]
  rw [pop,← card_image_of_injective _ σ.injective,he]

theorem pop_mark_le (u : Stub n r → Fin d) (σ : Pairing n r) (D : EdgeSet n r)
    (i : Fin d) : pop (markLabel u σ D) i.succ ≤ pop u i := by
  apply Nat.cast_le.mpr
  refine card_le_card fun x hx => ?_
  by_cases hh : σ x ∈ D <;> simp [markLabel,zero_ne_next,hh] at hx ⊢
  exact hx

structure Margin (u : Stub n r → Fin d) (a A z : ℝ) : Prop where
  retain : 0 ≤ a
  upper : a ≤ 1
  big : 0 < A
  base : 0 < n
  deg : 3 ≤ r
  unit : 1 ≤ z
  tol : A*z ≤ n
  pool : 4 ≤ A*(1-a)
  types : ∀ i, 0 < pop u i → 4*(n:ℝ) ≤ A*(a*pop u i)

structure Stable (u : Stub n r → Fin d) (σ : Pairing n r) (D : EdgeSet n r)
    (a A z : ℝ) : Prop extends Accurate u σ D a z, Margin u a A z where
  size : D.card = removed n r a

theorem Stable.error (h : Stable u σ D a A z) :
    |pop (markLabel u σ D) 0 - (1-a)*((n:ℝ)*r)| ≤ z := by
  rw [pop_mark_zero,h.size,abs_sub_comm,← Nat.cast_mul]
  obtain ⟨h₁,h₂⟩ := retention_error n r h.upper
  rw [abs_of_nonneg h₁]
  exact h₂.trans h.unit

theorem Stable.pool_size (h : Stable u σ D a A z) :
    2*(n:ℝ) ≤ A * pop (markLabel u σ D) 0 := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hr : (1:ℝ) ≤ r := Nat.one_le_cast.mpr (by have := h.deg; omega)
  have ht := (mul_le_mul_of_nonneg_right h.pool (mul_nonneg hn (Nat.cast_nonneg r))).trans
    (le_refl _)
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp h.error).1 h.big.le
  nlinarith [h.tol,mul_le_mul_of_nonneg_left hr hn]

theorem Stable.kept (h : Stable u σ D a A z) {i : Fin d} (hi : 0 < pop u i) :
    2*(n:ℝ) ≤ A * pop (markLabel u σ D) i.succ := by
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp (h.singles i)).1 h.big.le
  nlinarith [h.tol,h.types i hi,Nat.cast_nonneg (α := ℝ) n]

theorem Stable.absent (h : Stable u σ D a A z) (i : Fin d) :
    pop (markLabel u σ D) i.succ = 0 ↔ pop u i = 0 := by
  constructor
  · intro hi
    by_contra hj
    have hh := h.kept (lt_of_le_of_ne (show 0 ≤ pop u i from Nat.cast_nonneg _) (Ne.symm hj))
    have hn : (0:ℝ) < n := Nat.cast_pos.mpr h.base
    rw [hi,mul_zero] at hh
    linarith
  · intro hi
    exact le_antisymm ((pop_mark_le u σ D i).trans_eq hi) (Nat.cast_nonneg _)

theorem Stable.classes (h : Stable u σ D a A z) : large (markLabel u σ D) A := by
  intro x
  have hp := pop_pos (markLabel u σ D) x
  change 2*(n:ℝ) ≤ A * pop (markLabel u σ D) (markLabel u σ D x)
  generalize markLabel u σ D x = i at hp ⊢
  refine Fin.cases (fun _ => h.pool_size) (fun j hj => h.kept ?_) i hp
  exact lt_of_le_of_ne (Nat.cast_nonneg _) (fun he => hj.ne' ((h.absent j).mpr he.symm))

end Virial.RandomMatching.Inverse.Noise
