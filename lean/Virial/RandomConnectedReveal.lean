import Virial.RandomConnectedPlant
import Virial.RandomNoiseSizes

/-!
# Adaptive one-draw estimates with unequal class widths

The forbidden target set may depend on all previous answers. A source
swap that fixes the queried domain preserves both that set and its test.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}

variable {k : ℕ}

def reversePair (n r : ℕ) : Equiv.Perm (Pairing n r) :=
  ⟨fun p => p.symm,fun p => p.symm,fun _ => rfl,fun _ => rfl⟩

def backwards (P : Law (Pairing n r)) : Law (Pairing n r) where
  mass p := P.mass p.symm
  nonneg _ := P.nonneg _
  total := by
    have he := Equiv.sum_comp (reversePair n r) P.mass
    rw [Lift.total] at he
    have ht := hasSum_fintype (fun p : Pairing n r => P.mass (reversePair n r p))
    rw [he] at ht
    exact ht

theorem backwards_avg (P : Law (Pairing n r)) (f : Pairing n r → ℝ) :
    expectation (backwards P) f = expectation P (fun p => f p.symm) := by
  unfold expectation
  conv_lhs => rw [← Equiv.sum_comp (reversePair n r)]
  rfl

theorem backwards_blocks (hP : Blocks P A) : Blocks (backwards P) A := by
  obtain ⟨d,u,v,c,hc,he⟩ := hP
  obtain ⟨p,hp⟩ := Noise.atom P
  have ht : ∀ x, v (p x) = u x := by
    by_contra h
    rw [he,if_neg h] at hp
    exact lt_irrefl _ hp
  refine ⟨d,v,u,c,?_,?_⟩
  · intro x
    change 2*(n:ℝ) ≤ A * Noise.pop u (u x)
    rw [Noise.pop_balance ht,← ht x]
    exact hc (p x)
  · intro q
    have hh : (∀ x, v (q.symm x) = u x) ↔ ∀ y, u (q y) = v y := by
      exact ⟨fun h y => by simpa using (h (q y)).symm,
        fun h y => by simpa using (h (q.symm y)).symm⟩
    change P.mass q.symm = _
    rw [he,if_congr hh rfl rfl]

/-- A weighted fresh exposure. Both observables only have to agree
on pairs of inputs with identical previous answers. -/
theorem adaptive_hit (hP : Blocks P A) (hn : 0 < n) (hA : 0 ≤ A)
    {s : EdgeSet n r} {x : Stub n r} (hx : x ∉ s) (hs : A * s.card ≤ (n:ℝ))
    (f : Pairing n r → ℝ) (W : Pairing n r → EdgeSet n r)
    (hf : ∀ p, 0 ≤ f p)
    (hread : ∀ p q : Pairing n r, (∀ y ∈ s, p y = q y) → f p = f q ∧ W p = W q)
    (hk : ∀ p, (W p).card ≤ k) :
    expectation P (fun p => if p x ∈ W p then f p else 0) ≤
      A * k / n * expectation P f := by
  obtain ⟨B,hB,hσ⟩ := (backwards_blocks hP).symmetry x
  let T := B \ s
  have hT : (n:ℝ) ≤ A * T.card := by
    have h : B ⊆ T ∪ s := by
      intro a ha
      by_cases he : a ∈ s
      · exact mem_union_right _ he
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,he⟩)
    have h1 : (B.card:ℝ) ≤ (T.card:ℝ) + s.card := by
      exact_mod_cast (card_le_card h).trans (card_union_le _ _)
    linarith [mul_le_mul_of_nonneg_left h1 hA]
  let F := fun (z : Stub n r) (p : Pairing n r) => if p z ∈ W p then f p else 0
  have he (z) (hz : z ∈ T) : expectation P (F x) = expectation P (F z) := by
    let τ := Equiv.swap x z
    have hp (p : Pairing n r) : P.mass (Noise.pre τ p) = P.mass p := by
      have hh := hσ z (mem_sdiff.mp hz).1 p.symm
      change P.mass ((p.symm.trans (Equiv.swap x z)).symm) = _ at hh
      have hi : (p.symm.trans (Equiv.swap x z)).symm = Noise.pre τ p := by
        apply Equiv.ext
        intro t
        simp [Noise.pre,τ]
      rw [hi] at hh
      exact hh
    unfold expectation
    rw [← Equiv.sum_comp (Noise.pre τ)]
    refine sum_congr rfl fun p _ => ?_
    obtain ⟨h1,h2⟩ := hread (Noise.pre τ p) p (by
      intro y hy
      change p (Equiv.swap x z y) = p y
      rw [Equiv.swap_apply_of_ne_of_ne (fun e : y = x => hx (e ▸ hy))
        (fun e : y = z => (mem_sdiff.mp hz).2 (e ▸ hy))])
    have h3 : Noise.pre τ p x = p z := congrArg p (Equiv.swap_apply_left _ _)
    simp only [hp,F,h1,h2,h3]
  have h0 : 0 ≤ expectation P (F x) := by
    refine sum_nonneg fun p _ => mul_nonneg (P.nonneg p) ?_
    unfold F
    split <;> simp [hf]
  have ht : (T.card:ℝ) * expectation P (F x) ≤ (k:ℝ) * expectation P f := by
    rw [← nsmul_eq_mul,← sum_const,sum_congr rfl he]
    unfold expectation
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun p _ => ?_
    have hw : (T.filter fun z => p z ∈ W p).card ≤ k :=
      le_trans (card_le_card_of_injOn p (fun a ha => (mem_filter.mp ha).2)
        p.injective.injOn) (hk p)
    simp only [F,mul_ite,mul_zero,← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (mul_nonneg (P.nonneg _) (hf _))
  change expectation P (F x) ≤ _
  rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n),mul_comm _ (n:ℝ)]
  refine (mul_le_mul_of_nonneg_right hT h0).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left ht hA

end Virial.RandomMatching.Connected
