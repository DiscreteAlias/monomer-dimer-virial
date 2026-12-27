import Virial.CountInterlace

/-! The cardinalities multiplied by powers of the activity have no
valley, and the largest term costs at most a factor of |s|+1. -/
noncomputable section
namespace Virial.Dimer

private theorem descent {w : ℕ → ℝ} {k i : ℕ} (hki : k ≤ i) (h : w i < w k) :
    ∃ j < i, w (j+1) < w j := by
  induction i, hki using Nat.le_induction with
  | base => exact (lt_irrefl _ h).elim
  | succ i _ ih =>
    rcases lt_or_ge (w (i+1)) (w i) with hd | hd
    · exact ⟨i,Nat.lt_succ_self _,hd⟩
    obtain ⟨j,hj,hw⟩ := ih (hd.trans_lt h)
    exact ⟨j,hj.trans (Nat.lt_succ_self _),hw⟩

private theorem no_valley {w : ℕ → ℝ} (hn : ∀ i, 0 ≤ w i)
    (hc : ∀ i j : ℕ, j ≤ i → w (i+1) * w j ≤ w (j+1) * w i)
    {k i l : ℕ} (hk : k ≤ i) (hl : i ≤ l) : w k ≤ w i ∨ w l ≤ w i := by
  rcases le_or_gt (w k) (w i) with h | h
  · exact Or.inl h
  right
  obtain ⟨j,hj,hw⟩ := descent hk h
  induction l, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ l h ih =>
    refine le_trans ?_ ih
    apply (mul_le_mul_iff_left₀ ((hn _).trans_lt hw)).mp
    rw [mul_comm (w l)]
    exact (hc l j (hj.le.trans h)).trans (mul_le_mul_of_nonneg_right hw.le (hn l))

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (s : Finset V)

def weight (t : ℝ) (k : ℕ) : ℝ := (count G s k : ℝ) * t^k

theorem weight_pos {k : ℕ} {t : ℝ} (ht : 0 < t) :
    0 < weight G s t k ↔ 0 < count G s k := by
  rw [weight,mul_pos_iff_of_pos_right (pow_pos ht k),Nat.cast_pos]

theorem weight_le_Z {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 0 < count G s k) :
    weight G s t k ≤ Z G s t := by
  rw [Z_by_size,weight]
  exact Finset.single_le_sum (f := fun j => (count G s j : ℝ) * t^j)
    (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le (count_le_vertices G hk)))

theorem peak {t : ℝ} (ht : 0 < t) :
    ∃ k, 0 < count G s k ∧ Z G s t ≤ ((s.card : ℝ)+1) * weight G s t k := by
  have h0 : 0 ∈ Finset.range (s.card+1) := Finset.mem_range.mpr (Nat.succ_pos _)
  obtain ⟨k,_,hmax⟩ := Finset.exists_max_image (Finset.range (s.card+1))
    (weight G s t) ⟨0,h0⟩
  refine ⟨k,(weight_pos G s ht).mp (((weight_pos G s ht).mpr
    (by rw [count_zero]; exact Nat.one_pos : 0 < count G s 0)).trans_le (hmax 0 h0)),?_⟩
  rw [Z_by_size]
  calc
    _ ≤ ∑ _j ∈ Finset.range (s.card+1), weight G s t k := Finset.sum_le_sum hmax
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem weight_between [G.LocallyFinite] {t : ℝ} (ht : 0 < t)
    {k i l : ℕ} (hk : k ≤ i) (hl : i ≤ l) :
    weight G s t k ≤ weight G s t i ∨ weight G s t l ≤ weight G s t i := by
  refine no_valley (w := weight G s t) (fun j => by unfold weight; positivity) ?_ hk hl
  intro u v huv
  have hc : (count G s (u+1) : ℝ) * count G s v ≤ (count G s (v+1) : ℝ) * count G s u := by
    exact_mod_cast (count_shape G s).1 u v huv
  unfold weight
  rw [pow_succ,pow_succ]
  calc
    _ = ((count G s (u+1) : ℝ) * count G s v) * (t^u * t^v * t) := by ring
    _ ≤ ((count G s (v+1) : ℝ) * count G s u) * (t^u * t^v * t) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

end Virial.Dimer
