import Virial.RandomLiftFree

/-! The exact distribution within equal-sized edge fibres. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation Stein Forcing

variable {n r D N k : ℕ} {P : Law (Pairing n r)} {u v : Stub n r → Fin D}

structure Uniform (P : Law (Pairing n r)) (u v : Stub n r → Fin D) (N : ℕ) : Prop where
  card : ∀ y, (univ.filter fun z => v z = v y).card = N
  flat : ∃ w : ℝ, ∀ p, P.mass p = if ∀ a, v (p a) = u a then w else 0

theorem Uniform.blocks (h : Uniform P u v N) {A : ℝ} (ha : 2*(n:ℝ) ≤ A*N) :
    Blocks P A := by
  obtain ⟨w,hw⟩ := h.flat
  exact ⟨D,u,v,w,by intro y; rw [h.card]; exact ha,hw⟩

theorem Uniform.support (h : Uniform P u v N) {p : Pairing n r} (hp : P.mass p ≠ 0) :
    ∀ a, v (p a) = u a := by
  obtain ⟨w,hw⟩ := h.flat
  by_contra he
  exact hp ((hw p).trans (if_neg he))

theorem Uniform.bounds (h : Uniform P u v N) (p : Pairing n r)
    (hp : ∀ a, v (p a) = u a) (s : EdgeSet n r) (hk : s.card ≤ k) (hn : k ≤ N) :
    ((N:ℝ)-k)^s.card * weight P p s ≤ 1 ∧ 1 ≤ (N:ℝ)^s.card * weight P p s := by
  obtain ⟨w,hw⟩ := h.flat
  have h₀ : 0 ≤ (N:ℝ)-k := sub_nonneg.mpr (by exact_mod_cast hn)
  induction s using Finset.induction_on with
  | empty => simp [weight,prob,expectation,word_fits_iff,total]
  | @insert x s hx ih =>
    rw [card_insert_of_notMem hx] at hk ⊢
    obtain ⟨hl,hu⟩ := ih (by omega)
    have ht : (↑(free v p s x).card:ℝ) ≤ N := by
      exact_mod_cast ((card_le_card (sdiff_subset :
        free v p s x ⊆ (univ.filter fun y => v y = v (p x)))).trans_eq (h.card _))
    have hb : (N:ℝ)-k ≤ (free v p s x).card := by
      have he := free_diff p v x ∅ s
      have hh : (free v p ∅ x).card = N := by simp [free,h.card]
      rw [hh,empty_union] at he
      linarith [show (s.card:ℝ)+1 ≤ k by exact_mod_cast hk]
    rw [← weight_step hw hp hx] at hl hu
    rw [pow_succ,pow_succ,mul_assoc,mul_assoc]
    have hz : 0 ≤ weight P p (insert x s) := nonneg _ _
    exact ⟨le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hz)
      (by positivity)) hl, hu.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ht hz) (by positivity))⟩


def Separated (u v : Stub n r → Fin D) :=
  ∀ (x y : Fin n) (i j a b : Fin r), u (x,i) = v (y,a) → u (x,j) = v (y,b) → i = j

theorem Uniform.simplePair (h : Uniform P u v N) (hs : Separated u v)
    {p : Pairing n r} (hp : P.mass p ≠ 0) : SimplePair p := by
  intro x i j he
  change (p (x,i)).1 = (p (x,j)).1 at he
  have ht := h.support hp
  apply hs x (p (x,j)).1 i j (p (x,i)).2 (p (x,j)).2
  · rw [← he]
    exact (ht _).symm
  · exact (ht _).symm



theorem Uniform.exists_perm (h : Uniform P u v N) :
    ∃ p : Pairing n r, ∀ x, v (p x) = u x := by
  by_contra hn
  have hz (p) : P.mass p = 0 := by
    by_contra he
    exact hn ⟨p,h.support he⟩
  have he := total P
  simp [hz] at he

theorem Uniform.complete {I : Type} [Fintype I] (h : Uniform P u v N)
    (a b : I → Stub n r) (ha : Function.Injective a) (hb : Function.Injective b)
    (hc : ∀ i, u (a i) = v (b i)) :
    ∃ p : Pairing n r, (∀ x, v (p x) = u x) ∧ ∀ i, p (a i) = b i := by
  suffices ht : ∀ s : Finset I, ∃ p : Pairing n r,
      (∀ x, v (p x) = u x) ∧ ∀ i ∈ s, p (a i) = b i by
    simpa using ht univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨p,hp⟩ := h.exists_perm
    exact ⟨p,hp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨p,hp,hf⟩ := ih
    let τ := Equiv.swap (p (a i)) (b i)
    have ht : v (p (a i)) = v (b i) := (hp _).trans (hc i)
    have hv (y) : v (τ y) = v y := by
      by_cases h₁ : y = p (a i)
      · rw [h₁,Equiv.swap_apply_left,ht]
      by_cases h₂ : y = b i
      · rw [h₂,Equiv.swap_apply_right,ht]
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    refine ⟨p.trans τ,fun x => (hv _).trans (hp x),?_⟩
    intro j hj
    rcases mem_insert.mp hj with h|h
    · subst j; exact Equiv.swap_apply_left ..
    have hj' : j ≠ i := fun he => hi (he ▸ h)
    change τ (p (a j)) = b j
    rw [Equiv.swap_apply_of_ne_of_ne (fun e => hj' (ha (p.injective e)))
      (fun e => hj' (hb ((hf _ h).symm.trans e))),hf _ h]


end Virial.RandomMatching.Inverse.Lift
