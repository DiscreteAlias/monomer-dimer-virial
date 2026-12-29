import Virial.RandomNoiseSymmetry
import Virial.RandomNoiseInterior

/-!
# Exposure of a fresh stub under a weighted uniform lift

A nonnegative test may depend arbitrarily on the images of a set U
of already exposed stubs. Swapping two remaining stubs in a common
fibre leaves that test and the exact lift measure invariant.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle
open Inverse.Estimation Inverse.Lift Inverse.Noise

variable {n d b N k : ℕ} {u v : Inverse.Stub n d → Fin b} {P : Law (Pairing n d)}
  {U : EdgeSet n d} {f : Pairing n d → ℝ} {x z : Inverse.Stub n d}

def Reads (U : EdgeSet n d) (f : Pairing n d → ℝ) :=
  ∀ p q : Pairing n d, (∀ x ∈ U, p x = q x) → f p = f q

def markedHit (f : Pairing n d → ℝ) (W : EdgeSet n d) (x : Inverse.Stub n d) (p : Pairing n d) :=
  if p x ∈ W then f p else 0

theorem same_fibre (h : Uniform P u v N) (hf : Reads U f) (hx : x ∉ U)
    (hz : z ∉ U) (he : u z = u x) (W : EdgeSet n d) :
    expectation P (markedHit f W x) = expectation P (markedHit f W z) := by
  let σ := Equiv.swap x z
  have hs (a) : u (σ a) = u a := by
    by_cases h1 : a = x
    · rw [h1,Equiv.swap_apply_left,he]
    by_cases h2 : a = z
    · rw [h2,Equiv.swap_apply_right,he]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hp (p : Pairing n d) : P.mass (pre σ p) = P.mass p := by
    obtain ⟨w,hw⟩ := h.flat
    have hm : (∀ a, v (pre σ p a) = u a) ↔ ∀ a, v (p a) = u a := by
      constructor
      · intro H a
        obtain ⟨c,rfl⟩ := σ.surjective a
        exact (H c).trans (hs _).symm
      · exact fun H a => (H (σ a)).trans (hs a)
    rw [hw,hw p,if_congr hm rfl rfl]
  unfold expectation
  rw [← Equiv.sum_comp (pre σ)]
  refine sum_congr rfl fun p _ => ?_
  have h1 : f (pre σ p) = f p := by
    refine hf _ _ fun a ha => ?_
    change p (σ a) = p a
    rw [Equiv.swap_apply_of_ne_of_ne (fun he : a = x => hx (he ▸ ha)) (fun he : a = z => hz (he ▸ ha))]
  have h2 : pre σ p x = p z := congrArg p (Equiv.swap_apply_left _ _)
  rw [hp,markedHit,markedHit,h1,h2]

theorem exposure (h : Uniform P u v N) (hf : Reads U f) (hn : ∀ p, 0 ≤ f p)
    (hx : x ∉ U) (hk : U.card ≤ k) (hk' : k < N) (W : EdgeSet n d) :
    expectation P (markedHit f W x) ≤ (W.card:ℝ)/(N-k:ℝ) * expectation P f := by
  let B := univ.filter fun a => u a = u x
  let T := B \ U
  obtain ⟨z,hz⟩ := h.exists_perm
  have hc : (B.card:ℝ) = N := by
    have he := pop_balance hz (u x)
    rw [← hz x] at he
    unfold pop at he
    rw [h.card] at he
    rw [hz] at he
    exact he
  have ht : (N:ℝ)-k ≤ T.card := by
    have hs : B ⊆ T ∪ U := by
      intro i hi
      by_cases he : i ∈ U
      · exact mem_union_right _ he
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,he⟩)
    have hb : (B.card:ℝ) ≤ T.card + (U.card:ℝ) := by
      exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
    linarith [show (U.card:ℝ) ≤ k by exact_mod_cast hk]
  have h0 : 0 ≤ expectation P (markedHit f W x) := by
    refine sum_nonneg fun p _ => mul_nonneg (P.nonneg _) ?_
    unfold markedHit
    split <;> simp [hn]
  have hpos : 0 < (N:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk')
  rw [div_mul_eq_mul_div,le_div_iff₀ hpos,mul_comm]
  refine (mul_le_mul_of_nonneg_right ht h0).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  have he (a) (ha : a ∈ T) :
      expectation P (markedHit f W x) = expectation P (markedHit f W a) :=
    same_fibre h hf hx (mem_sdiff.mp ha).2 (mem_filter.mp (mem_sdiff.mp ha).1).2 W
  rw [sum_congr rfl he]
  unfold expectation
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun p _ => ?_
  have hw : (T.filter fun a => p a ∈ W).card ≤ W.card :=
    card_le_card_of_injOn p (fun a ha => (mem_filter.mp ha).2) p.injective.injOn
  simp only [markedHit,mul_ite,mul_zero,← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (mul_nonneg (P.nonneg _) (hn _))

end Virial.RandomMatching.Bicycle
