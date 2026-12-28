import Virial.RandomMeanInverse

/-!
# Finite double-row estimates

The leading row count replaces each descending factorial by a power.
The numerator and denominator losses can both be bounded by e²/n.
For odd degree the leading row count is still useful in bounding the excess.
-/

noncomputable section

namespace Virial.RandomMatching

variable {n r e a : ℕ}

def doubleLead (n r a : ℕ) : ℝ :=
  (n : ℝ)^a * (r.choose 2 : ℝ)^a / a.factorial

theorem doubleLead_nonneg (n r a : ℕ) : 0 ≤ doubleLead n r a := by
  unfold doubleLead
  positivity

private def chooseBase (n a : ℕ) : ℝ := (n : ℝ)^a / a.factorial

private lemma chooseBase_nonneg (n a : ℕ) : 0 ≤ chooseBase n a := by
  unfold chooseBase
  positivity

private lemma chooseBase_upper (n a : ℕ) : (n.choose a : ℝ) ≤ chooseBase n a := by
  have hf : 0 < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [chooseBase, le_div_iff₀ hf, mul_comm]
  exact_mod_cast (show a.factorial * n.choose a ≤ n^a by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _)

private lemma chooseBase_lower (hn : 0 < n) (ha : a ≤ n) {z : ℝ}
    (hz : (a : ℝ)^2 / n ≤ z) : (1-z) * chooseBase n a ≤ (n.choose a : ℝ) := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hf : 0 < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hu : (a : ℝ) / n ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast ha)
  have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -((a : ℝ) / n)) a
  rw [chooseBase, ← mul_div_assoc, div_le_iff₀ hf, mul_comm (n.choose a : ℝ),
    ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ ≤ (1 - (a : ℝ)^2 / n) * (n : ℝ)^a :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left hz 1) (by positivity)
    _ = (1 + (a : ℝ) * (-((a : ℝ) / n))) * (n : ℝ)^a := by ring
    _ ≤ (1 + -((a : ℝ) / n))^a * (n : ℝ)^a :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = ((n : ℝ) - a)^a := by
      rw [← mul_pow, add_mul, one_mul, neg_mul, div_mul_cancel₀ _ hp.ne', sub_eq_add_neg]
    _ ≤ _ := by
      rw [← Nat.cast_sub ha]
      exact_mod_cast le_trans (Nat.pow_le_pow_left
        (show n-a ≤ n+1-a by omega) a) (Nat.pow_sub_le_descFactorial n a)

private lemma chooseBase_succ (hn : 0 < n) (a : ℕ) :
    chooseBase n a = (((a : ℝ)+1) / n) * chooseBase n (a+1) := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hf : 0 < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  unfold chooseBase
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

private lemma double_denominator (hr : 3 ≤ r) (hn : 0 < n) (he : e ≤ n) :
    0 < ((n*r).choose e : ℝ) ∧
      (1 - (e : ℝ)^2/n) * chooseBase (n*r) e ≤ ((n*r).choose e : ℝ) := by
  have hnr : n ≤ n*r := Nat.le_mul_of_pos_right n (by omega)
  refine ⟨Nat.cast_pos.mpr (Nat.choose_pos (he.trans hnr)),
    chooseBase_lower (hn.trans_le hnr) (he.trans hnr) ?_⟩
  exact div_le_div_of_nonneg_left (sq_nonneg _) (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hnr)

private lemma doubleLead_base (n r a : ℕ) :
    doubleLead n r a = chooseBase n a * (r.choose 2 : ℝ)^a := by
  rw [doubleLead, chooseBase, div_mul_eq_mul_div]

theorem card_doubleSets_le_doubleLead (n r e : ℕ) :
    ((doubleSets n r e).card : ℝ) ≤ doubleLead n r (e/2) := by
  by_cases h : e = 2*(e/2)
  · obtain ⟨a, rfl⟩ : ∃ a, e = 2*a := ⟨e/2, h⟩
    rw [card_doubleSets, Nat.cast_mul, Nat.cast_pow, show 2*a/2 = a by omega, doubleLead_base]
    exact mul_le_mul_of_nonneg_right (chooseBase_upper n a) (by positivity)
  · obtain ⟨a, rfl⟩ : ∃ a, e = 2*a+1 := ⟨e/2, by omega⟩
    rw [card_doubleSets_odd, Nat.cast_zero]
    exact doubleLead_nonneg _ _ _

private lemma double_card_lower (r : ℕ) (hn : 0 < n) (he : e ≤ n) (h : e = 2*(e/2)) :
    (1 - (e : ℝ)^2 / n) * doubleLead n r (e/2) ≤ ((doubleSets n r e).card : ℝ) := by
  have ha : e/2 ≤ e := by omega
  have hcard : (doubleSets n r e).card = n.choose (e/2) * (r.choose 2)^(e/2) :=
    (congrArg (fun j => (doubleSets n r j).card) h).trans (card_doubleSets n r (e/2))
  have hz : ((e/2 : ℕ) : ℝ)^2 / n ≤ (e : ℝ)^2 / n :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr ha) 2)
      (by positivity)
  rw [hcard, Nat.cast_mul, Nat.cast_pow, doubleLead_base, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (chooseBase_lower hn (ha.trans he) hz) (by positivity)

private lemma doubleLead_square (hr : 3 ≤ r) (n a : ℕ) :
    doubleLead n r a ^ 2 = occSeries r (2*a) * chooseBase (n*r) (2*a) := by
  have hr₀ : 0 < r := by omega
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr₀
  have hf : 0 < ((2*a).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ht : occSeries r (2*a) = Occupancy.evenValue r a :=
    (occSeries_even hr a).trans (Occupancy.evenValue_eq hr₀ a).symm
  have hd : Occupancy.evenValue r a * ((r : ℝ)^(2*a) / (2*a).factorial) =
      (Occupancy.leading r a)^2 := by
    unfold Occupancy.evenValue
    exact div_mul_cancel₀ _ (by positivity)
  have hu : doubleLead n r a = (n : ℝ)^a * Occupancy.leading r a := by
    rw [doubleLead, Occupancy.leading, mul_div_assoc]
  have hb : chooseBase (n*r) (2*a) =
      (n : ℝ)^(2*a) * ((r : ℝ)^(2*a) / (2*a).factorial) := by
    rw [chooseBase, Nat.cast_mul, mul_pow, mul_div_assoc]
  rw [hu, mul_pow, ← pow_mul, Nat.mul_comm a 2, ← hd, ht, hb]
  ring

private lemma doubleLead_square_even (hr : 3 ≤ r) (n : ℕ) (h : e = 2*(e/2)) :
    doubleLead n r (e/2) ^ 2 = occSeries r e * chooseBase (n*r) e := by
  have hh := doubleLead_square hr n (e/2)
  rwa [← h] at hh

private lemma double_ratio_upper {R L c z t : ℝ} (hc : 0 < c)
    (hl : 0 ≤ L) (hb : (1-z)*L ≤ c) (hz : z ≤ 1/2) (ht : 0 ≤ t)
    (hs : R^2 = t*L) : R^2 / c ≤ 2*t := by
  have hL : L ≤ 2*c := by linarith only [hb, mul_le_mul_of_nonneg_right hz hl]
  rw [div_le_iff₀ hc, hs]
  linarith only [mul_le_mul_of_nonneg_left hL ht]

theorem doubleLead_even_bound (hr : 3 ≤ r) (hn : 0 < n) (he : e ≤ n)
    (hz : (e : ℝ)^2/n ≤ 1/2) (h : e = 2*(e/2)) :
    doubleLead n r (e/2) ^ 2 / ((n*r).choose e : ℝ) ≤ 2 * ((r : ℝ)-1)^e := by
  obtain ⟨hc, hb⟩ := double_denominator hr hn he
  exact (double_ratio_upper hc (chooseBase_nonneg _ _) hb hz (occSeries_nonneg hr e)
    (doubleLead_square_even hr n h)).trans
      (mul_le_mul_of_nonneg_left (occSeries_le hr e) (by norm_num))

theorem doubleLead_odd_bound (hr : 3 ≤ r) (hn : 0 < n) (he : e ≤ n)
    (hz : (e : ℝ)^2/n ≤ 1/2) (h : e = 2*(e/2)+1) :
    doubleLead n r (e/2) ^ 2 / ((n*r).choose e : ℝ) ≤
      2 * ((r : ℝ)-1)^e * (e : ℝ) / n := by
  obtain ⟨hc, hb⟩ := double_denominator hr hn he
  have hnr : n ≤ n*r := Nat.le_mul_of_pos_right n (by omega)
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hq : 1 ≤ (r : ℝ)-1 := by linarith
  have hcast : ((2*(e/2) : ℕ) : ℝ) + 1 = (e : ℝ) := by exact_mod_cast h.symm
  have hs : doubleLead n r (e/2)^2 =
      (occSeries r (2*(e/2)) * ((e : ℝ) / ((n*r : ℕ) : ℝ))) * chooseBase (n*r) e := by
    rw [doubleLead_square hr n (e/2), chooseBase_succ (hn.trans_le hnr) (2*(e/2)),
      hcast, ← h, mul_assoc]
  have hu := (occSeries_le hr (2*(e/2))).trans
    (pow_le_pow_right₀ hq (by omega : 2*(e/2) ≤ e))
  have hv : (e : ℝ) / ((n*r : ℕ) : ℝ) ≤ (e : ℝ) / n :=
    div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hnr)
  have ht := mul_nonneg (occSeries_nonneg hr (2*(e/2)))
    (show 0 ≤ (e : ℝ) / ((n*r : ℕ) : ℝ) by positivity)
  refine (double_ratio_upper hc (chooseBase_nonneg _ _) hb hz ht hs).trans ?_
  calc
    _ ≤ 2 * (((r : ℝ)-1)^e * ((e : ℝ)/n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hu hv (by positivity)
        (pow_nonneg (by linarith : 0 ≤ (r : ℝ)-1) _)) (by norm_num)
    _ = _ := by ring

private lemma double_ratio_error {d R L c z t Q : ℝ} (hd : 0 ≤ d)
    (hlo : (1-z)*R ≤ d) (hhi : d ≤ R) (hc : 0 < c) (hl : 0 ≤ L)
    (hb : (1-z)*L ≤ c) (hu : c ≤ L) (hz₀ : 0 ≤ z) (hz : z ≤ 1/2)
    (ht : 0 ≤ t) (hq : t ≤ Q) (hs : R^2 = t*L) :
    |d^2 / c - t| ≤ 2*z*Q := by
  have hL : L ≤ 2*c := by linarith only [hb, mul_le_mul_of_nonneg_right hz hl]
  have hL' : L ≤ c + 2*z*c := by
    linarith only [hb, mul_le_mul_of_nonneg_left hL hz₀]
  have hhigh := pow_le_pow_left₀ hd hhi 2
  have hlow : (1-2*z)*R^2 ≤ d^2 := by
    calc
      _ ≤ (1-z)^2 * R^2 := mul_le_mul_of_nonneg_right
        (by nlinarith only [sq_nonneg z]) (sq_nonneg R)
      _ = ((1-z)*R)^2 := (mul_pow _ _ _).symm
      _ ≤ d^2 := pow_le_pow_left₀ (mul_nonneg (by linarith) (hd.trans hhi)) hlo 2
  rw [hs] at hhigh hlow
  have h₁ := mul_le_mul_of_nonneg_left hu (mul_nonneg (by linarith : 0 ≤ 1-2*z) ht)
  have h₂ := mul_le_mul_of_nonneg_left hL' ht
  have h₃ := mul_le_mul_of_nonneg_left hq (mul_nonneg hz₀ hc.le)
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hc, div_le_iff₀ hc]
  constructor <;> linarith only [hlow, hhigh, h₁, h₂, h₃]

theorem double_mean_error (hr : 3 ≤ r) (hn : 0 < n) (he : e ≤ n)
    (hz : (e : ℝ)^2/n ≤ 1/2) :
    |((doubleSets n r e).card : ℝ)^2 / ((n*r).choose e : ℝ) - occSeries r e| ≤
      2 * ((e : ℝ)^2 / n) * ((r : ℝ)-1)^e := by
  by_cases h : e = 2*(e/2)
  · obtain ⟨hc,hb⟩ := double_denominator hr hn he
    have hd : (0 : ℝ) ≤ (doubleSets n r e).card := Nat.cast_nonneg _
    have hz₀ : 0 ≤ (e : ℝ)^2 / n := div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)
    exact double_ratio_error hd (double_card_lower r hn he h)
      (card_doubleSets_le_doubleLead n r e) hc (chooseBase_nonneg _ _) hb
      (chooseBase_upper _ _) hz₀ hz (occSeries_nonneg hr e)
      (occSeries_le hr e) (doubleLead_square_even hr n h)
  · obtain ⟨a, rfl⟩ : ∃ a, e = 2*a+1 := ⟨e/2, by omega⟩
    have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
    have hq : 0 < (r : ℝ)-1 := by linarith
    rw [card_doubleSets_odd, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_div,
      occSeries_odd hr a, sub_zero, abs_zero]
    positivity

end Virial.RandomMatching
