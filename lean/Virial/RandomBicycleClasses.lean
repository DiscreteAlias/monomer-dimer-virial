import Virial.RandomBicycleStep
import Virial.RandomBicycleGroup

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Explore

variable {n k m N : ℕ} {x y : Port n} {Z : EdgeSet n 9} {K : Kernel n N}
  {D : Finset (Vertex n)} {A : Finset (Port n)} {s : Finset (Datum n)}

def Estimate (K : Kernel n N) (k m : ℕ) :=
  ∀ (s : Finset (Datum n)) (Z : EdgeSet n 9) (D : Finset (Vertex n)) (A : Finset (Port n)),
    (∀ a ∈ s, State a Z D A m) → consistent s Z →
      ∑ a ∈ s, bill K k a Z D A ≤ pace k m

theorem class_fee (ih : Estimate K k m) (hn : 0 < N)
    (hs : ∀ a ∈ s, State a Z D A (m+1)) (hc : consistent s Z) (hx : x ∈ A)
    (hp : ∀ a ∈ s, peer a.2 x = y) (S : Finset (Fin 9))
    (hq : ∀ a ∈ s, y.1 ∉ D → rest a y = S) :
    ∑ a ∈ s, bill K k a Z D A ≤ K.W x y * charge k N S.card D y * pace k m := by
  have hb := bend_pos k
  have hr := yield_pos k N hn
  have hw := K.pos x y
  have hf : 0 ≤ K.W x y * charge k N S.card D y := by
    unfold charge
    split_ifs <;> positivity
  rcases s.eq_empty_or_nonempty with hh|⟨b,hb'⟩
  · rw [hh,sum_empty]
    exact mul_nonneg hf (pace_pos _ _).le
  let i := lead b.2 x
  let Q := advance A D x y S
  have he (a : Datum n) (ha : a ∈ s) :
      lead a.2 x = i ∧ a.2 (lead a.2 x) = b.2 i :=
    peer_agree ((hp a ha).trans (hp b hb').symm)
  have hQ (a : Datum n) (ha : a ∈ s) : advance A D x y (rest a y) = Q := by
    by_cases hh : y.1 ∈ D
    · simp [Q,advance,hh]
    · rw [hq a ha hh]; rfl
  have hN (a : Datum n) (ha : a ∈ s) : State a (insert i Z) (insert y.1 D) Q m := by
    have ht := (hs a ha).next hx (hp a ha)
    rw [(he a ha).1,hQ a ha] at ht
    exact ht
  have hC : consistent s (insert i Z) := by
    have hg (a : Datum n) (ha : a ∈ s) : a.2 i = b.2 i := by
      have ⟨h1,h2⟩ := he a ha
      rw [h1] at h2
      exact h2
    intro a ha c hc' j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact (hg a ha).trans (hg c hc').symm
    · exact hc a ha c hc' j hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih s _ _ _ hN hC) hf)
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  have ht := (hs a ha).bill_step K k hn hx (hp a ha)
  rw [(he a ha).1,hQ a ha] at ht
  by_cases hh : y.1 ∈ D
  · simpa only [charge,if_pos hh] using ht
  · rw [hq a ha hh] at ht
    exact ht

theorem new_fee (ih : Estimate K k m) (hn : 0 < N)
    (hs : ∀ a ∈ s, State a Z D A (m+1)) (hc : consistent s Z) (hx : x ∈ A)
    (hp : ∀ a ∈ s, peer a.2 x = y) (hy : y.1 ∉ D) :
    ∑ a ∈ s, bill K k a Z D A ≤ K.W x y * (8+512*(bend k)⁻¹) * pace k m := by
  have hopt (a : Datum n) (ha : a ∈ s) : rest a y ∈ options y.2 := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,(hs a ha).rest_size hx (hp a ha)⟩
    exact fun j hj => mem_erase.mpr ⟨(mem_erase.mp hj).1,mem_univ _⟩
  rw [collect (fun a => rest a y) _ _ _ hopt]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (turn_fee k y.2) (K.pos x y)) (pace_pos _ _).le)
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun S _ => ?_
  have hsub := filter_subset (fun a => rest a y = S) s
  have h := class_fee ih hn (fun a ha => hs a (hsub ha))
    (fun _ ha _ hb => hc _ (hsub ha) _ (hsub hb)) hx
    (fun _ ha => hp _ (hsub ha)) S (fun _ ha _ => (mem_filter.mp ha).2)
  simpa only [charge,if_neg hy] using h

end Virial.RandomMatching.Bicycle.Explore
