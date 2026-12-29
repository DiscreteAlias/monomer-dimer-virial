import Virial.RandomBicycleAdvance
import Virial.RandomBicyclePace

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Explore

variable {n k m N : ℕ} {a : Datum n} {x y : Port n} {Z : EdgeSet n 9}
  {D : Finset (Vertex n)} {A : Finset (Port n)}

theorem yield_pos (k N : ℕ) (hn : 0 < N) : 0 < reward k N := by
  have := bend_pos k
  unfold reward
  positivity

theorem step_new (k d e l : ℕ) (hd : 1 ≤ d) (hl : 1 ≤ l) (he : e = d - 1 + l) :
    bend k ^ d ≤ (if l = 1 then 1 else (bend k)⁻¹) * bend k ^ e := by
  have hb := bend_pos k
  split
  next hh => rw [one_mul,show e = d by omega]
  next hh =>
    rw [← div_eq_inv_mul,le_div_iff₀ hb,← pow_succ]
    exact pow_le_pow_right₀ (bend_one k) (by omega)

theorem State.bill_step (K : Kernel n N) (k : ℕ) (hn : 0 < N)
    (h : State a Z D A m) (hx : x ∈ A) (he : peer a.2 x = y) :
    bill K k a Z D A ≤ K.W x y * charge k N (rest a y).card D y *
      bill K k a (insert (lead a.2 x) Z) (insert y.1 D) (advance A D x y (rest a y)) := by
  have hl := (h.at_port hx).1
  have hs : a.1 \ insert (lead a.2 x) Z = (a.1 \ Z).erase (lead a.2 x) := by
    ext i
    simp only [mem_sdiff,mem_insert,mem_erase]
    tauto
  have hc : (a.1 \ Z).card = ((a.1 \ Z).erase (lead a.2 x)).card + 1 := by
    rw [card_erase_of_mem hl]
    have := card_pos.mpr (show (a.1 \ Z).Nonempty from ⟨_,hl⟩)
    omega
  have hw := K.pos x y
  have hp := product_pos K a.2 ((a.1 \ Z).erase (lead a.2 x))
  have hr := yield_pos k N hn
  unfold bill charge
  rw [hs,extract K (x := x) hl,he,hc]
  split
  next hy =>
    rw [insert_eq_of_mem hy,← h.shrink hx he hy (rest a y)]
    simp only [pow_add,pow_one]
    exact le_of_eq (by ring)
  next hy =>
    rw [card_insert_of_notMem hy]
    have hh := step_new k _ _ _ (card_pos.mpr ⟨x,hx⟩) (h.rest_size hx he hy)
      (h.grow hx hy (rest a y))
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    simp only [pow_add,pow_one]
    exact le_of_eq (by ring)

def consistent (s : Finset (Datum n)) (Z : EdgeSet n 9) :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ i ∈ Z, a.2 i = b.2 i

theorem stop_cost (K : Kernel n N) (k : ℕ) (hn : 0 < N) (s : Finset (Datum n))
    (hs : ∀ a ∈ s, State a Z D ∅ m) (hc : consistent s Z) :
    ∑ a ∈ s, bill K k a Z D ∅ ≤ pace k m := by
  have hu (a : Datum n) (ha : a ∈ s) : bill K k a Z D ∅ = 1 := by
    have h := hs a ha
    have he : D = vertices a.2 a.1 := Subset.antisymm h.good (by
      conv_lhs => rw [h.stop]
      exact h.seen)
    have hz : a.1 \ Z = ∅ := sdiff_eq_empty_iff_subset.mpr h.stop.le
    simp [bill,he,hz,product,(yield_pos k N hn).ne']
  have hw : s.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    have h1 := hs a ha
    have h2 := hs b hb
    have h3 := h1.rep
    have h4 := h2.rep
    rw [h1.stop] at h3
    rw [h2.stop] at h4
    exact Prod.ext (h1.stop.trans h2.stop.symm) (agree_unique h3 h4 (hc a ha b hb))
  rw [sum_congr rfl hu,sum_const,nsmul_eq_mul,mul_one]
  unfold pace
  exact (show (s.card:ℝ) ≤ 1 by exact_mod_cast hw).trans
    (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) m]) (one_le_pow₀ (by norm_num)))

end Virial.RandomMatching.Bicycle.Explore
