import Virial.RandomNoiseWeight
import Virial.RandomNoiseCensus

/-! Comparison on all prescriptions, including those with zero probability. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Stein Forcing
variable {n r d k : ℕ} {u v : Stub n r → Fin d} {P : Law (Pairing n r)}
  {s : EdgeSet n r} {A w : ℝ}

theorem realize_typed {I : Type} [Fintype I] (h : (types u v).Nonempty)
    (a b : I → Stub n r) (ha : Function.Injective a) (hb : Function.Injective b)
    (hc : ∀ i, u (a i) = v (b i)) :
    ∃ p : Pairing n r, (∀ x, v (p x) = u x) ∧ ∀ i, p (a i) = b i := by
  suffices ht : ∀ s : Finset I, ∃ p : Pairing n r,
      (∀ x, v (p x) = u x) ∧ ∀ i ∈ s, p (a i) = b i by
    simpa using ht univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨p,ht⟩ := h
    have hp := typed.mp ht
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

theorem product_bound (hA : 0 ≤ A) (hn : 0 < n)
    (hw : ∀ p, P.mass p = if ∀ x, v (p x) = u x then w else 0)
    (hv : large v A) (p : Pairing n r)
    (hk : s.card = k) (ha : A*k ≤ (n:ℝ)) (hf : factor n k A ≤ 1) :
    (1 - factor n k A) * Lift.weight P p s ≤ independent u v p s ∧
      independent u v p s ≤ Lift.weight P p s := by
  by_cases hc : ∀ x ∈ s, u x = v (p x)
  · obtain ⟨q,hq⟩ := atom P
    have ht : (types u v).Nonempty := by
      refine ⟨q,typed.mpr ?_⟩
      by_contra h
      rw [hw,if_neg h] at hq
      exact lt_irrefl _ hq
    obtain ⟨z,hz,he⟩ := realize_typed ht (fun i : ↥s => i.val) (fun i => p i.val)
      Subtype.val_injective (p.injective.comp Subtype.val_injective) (fun i => hc _ i.property)
    have h (x) (hx : x ∈ s) : z x = p x := he ⟨x,hx⟩
    have e : Lift.weight P p s = Lift.weight P z s := by
      rw [Lift.weight,Lift.weight,word_eq_of_fits ((word_fits_iff p z s).mpr h)]
    have f : independent u v p s = independent u v z s :=
      prod_congr rfl fun x hx => by rw [h x hx]
    rw [e,f]
    simpa only [hk,factor] using product_weight hA hn hw hv z hz hk.le ha hf
  · push Not at hc
    obtain ⟨x,hx,he⟩ := hc
    have hz : independent u v p s = 0 :=
      prod_eq_zero hx (by simp [edge,he])
    have hh : Lift.weight P p s = 0 := by
      apply sum_eq_zero
      intro q _
      by_cases ht : ∀ a, v (q a) = u a
      · have hn' : ¬ Fits (word p s) q := by
          intro H
          exact he (by rw [← (word_fits_iff _ _ _).mp H x hx,ht x])
        exact mul_eq_zero_of_right _ (if_neg hn')
      · exact mul_eq_zero_of_left ((hw q).trans (if_neg ht)) _
    simp [hz,hh]

open scoped Fin.NatCast
variable [NeZero k]

def costWord (u v : Stub n r → Fin d) (s t : Side n r k) :=
  ∏ i, edge u v (enter (s i)) (enter (t i)) *
    edge u v (leave (s (i+1))) (leave (t i))

theorem costWord_eq {s t : Side n r k} (hs : fresh s) (ht : fresh t) :
    costWord u v s t = independent u v (realize s t) (slots s) := by
  rw [independent,slots,prod_image (ends_inj hs).injOn,Fintype.prod_sum_type,
    costWord,prod_mul_distrib]
  have h := realized hs ht
  congr 1
  · refine prod_congr rfl fun i _ => ?_
    simp only [ends,Sum.elim_inl,Function.comp_apply,(h i).1]
  · rw [← Equiv.prod_comp (Equiv.addRight (1 : Fin k)) (fun j =>
      edge u v (ends s (Sum.inr j)) (realize s t (ends s (Sum.inr j))))]
    refine prod_congr rfl fun i _ => ?_
    change _ = edge u v (leave (s (i+1))) (realize s t (leave (s (i+1))))
    rw [(h i).2]

end Virial.RandomMatching.Inverse.Noise
