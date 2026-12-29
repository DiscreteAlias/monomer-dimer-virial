import Virial.RandomBicycleClasses

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Explore

variable {n k m N : ℕ} {x y : Port n} {Z : EdgeSet n 9} {K : Kernel n N}
  {D : Finset (Vertex n)} {A : Finset (Port n)} {s : Finset (Datum n)}

theorem old_total (ih : Estimate K k m) (hn : 0 < N) (hm : m < k)
    (hs : ∀ a ∈ s, State a Z D A (m+1)) (hc : consistent s Z) (hx : x ∈ A)
    (hp : ∀ a ∈ s, (peer a.2 x).1 ∈ D) :
    ∑ a ∈ s, bill K k a Z D A ≤ (2*k:ℕ) * (1/((k:ℝ)+1)^2) * pace k m := by
  rcases s.eq_empty_or_nonempty with hh|⟨b,hb⟩
  · rw [hh,sum_empty]
    exact mul_nonneg (by positivity) (pace_pos _ _).le
  have hg (a : Datum n) (ha : a ∈ s) : peer a.2 x ∈ A :=
    (hs a ha).peer_mem hx rfl (hp a ha)
  have hw : A.card ≤ 2*k := (hs b hb).width.trans (Nat.mul_le_mul_left 2 hm)
  rw [collect (fun a : Datum n => peer a.2 x) _ _ _ hg]
  calc
    _ ≤ ∑ _y ∈ A, (1/((k:ℝ)+1)^2) * pace k m := by
      refine sum_le_sum fun y hy => ?_
      have hd := ((hs b hb).at_port hy).2
      have hsub := filter_subset (fun a : Datum n => peer a.2 x = y) s
      have h := class_fee ih hn (fun a ha => hs a (hsub ha))
        (fun _ ha _ hb' => hc _ (hsub ha) _ (hsub hb')) hx
        (y := y) (fun _ ha => (mem_filter.mp ha).2) ∅ (fun _ _ hh => False.elim (hh hd))
      rw [charge,if_pos hd] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (pace_pos _ _).le)
      rw [← old_fee hn k]
      exact mul_le_mul_of_nonneg_right (K.small _ _)
        (mul_nonneg (yield_pos k N hn).le (sq_nonneg _))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw)
        (mul_nonneg (by positivity) (pace_pos _ _).le)

theorem new_total (ih : Estimate K k m) (hn : 0 < N)
    (hs : ∀ a ∈ s, State a Z D A (m+1)) (hc : consistent s Z) (hx : x ∈ A)
    (hp : ∀ a ∈ s, (peer a.2 x).1 ∉ D) :
    ∑ a ∈ s, bill K k a Z D A ≤ (8+512*(bend k)⁻¹) * pace k m := by
  rw [collect (fun a : Datum n => peer a.2 x) univ _ _ (fun _ _ => mem_univ _)]
  calc
    _ ≤ ∑ y, K.W x y * (8+512*(bend k)⁻¹) * pace k m := by
      refine sum_le_sum fun y _ => ?_
      have hsub := filter_subset (fun a : Datum n => peer a.2 x = y) s
      by_cases hy : y.1 ∈ D
      · have hz : s.filter (fun a => peer a.2 x = y) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro a ha
          obtain ⟨ha,he⟩ := mem_filter.mp ha
          exact hp a ha (he ▸ hy)
        rw [hz,sum_empty]
        have := bend_pos k
        exact mul_nonneg (mul_nonneg (K.pos _ _) (by positivity)) (pace_pos _ _).le
      · exact new_fee ih hn (fun a ha => hs a (hsub ha))
          (fun _ ha _ hb => hc _ (hsub ha) _ (hsub hb)) hx
          (fun _ ha => (mem_filter.mp ha).2) hy
    _ = _ := by rw [← sum_mul,← sum_mul,K.row,one_mul]

theorem estimate (K : Kernel n N) (hn : 0 < N) (hm : m ≤ k) : Estimate K k m := by
  induction m with
  | zero =>
    intro s Z D A hs hc
    rcases s.eq_empty_or_nonempty with hh|⟨b,hb⟩
    · rw [hh,sum_empty]
      exact (pace_pos _ _).le
    have hz : A = ∅ := card_eq_zero.mp (by have := (hs b hb).width; omega)
    subst A
    exact stop_cost K k hn s hs hc
  | succ m ih =>
    intro s Z D A hs hc
    rcases A.eq_empty_or_nonempty with hh|⟨x,hx⟩
    · subst A
      exact stop_cost K k hn s hs hc
    have hu := ih (by omega)
    let P := fun a : Datum n => (peer a.2 x).1 ∈ D
    have h₁ := filter_subset P s
    have h₂ := filter_subset (fun a => ¬P a) s
    refine le_trans ?_ (fee_limit (k := k) (m := m) hm)
    rw [← sum_filter_add_sum_filter_not s P,add_mul]
    exact add_le_add
      (old_total hu hn hm (fun a ha => hs a (h₁ ha))
        (fun _ ha _ hb => hc _ (h₁ ha) _ (h₁ hb)) hx (fun _ ha => (mem_filter.mp ha).2))
      (new_total hu hn (fun a ha => hs a (h₂ ha))
        (fun _ ha _ hb => hc _ (h₂ ha) _ (h₂ hb)) hx (fun _ ha => (mem_filter.mp ha).2))

end Virial.RandomMatching.Bicycle.Explore
