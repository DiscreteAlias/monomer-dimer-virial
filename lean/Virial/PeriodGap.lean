import Virial.Crystal

/-!
# Short vectors of the two-simplex lattice

Each half has a constant-vector relation. Reducing its integer coefficient
sum into the interval [-1, n-2] leaves very few possibilities for a short
vector, including the exceptional two negative vertices for n = 3.
-/

noncomputable section
open scoped InnerProductSpace

namespace Virial.Crystal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} {q : Color n → E}

private def tot (a : Fin n → ℤ) := ∑ i, a i
private def mass (a : Fin n → ℤ) := ∑ i, a i ^ 2
private def weigh (q : Color n → E) (p : Bool) (a : Fin n → ℤ) :=
  ∑ i, (a i : ℝ) • q (p, i)

private def Rep (q : Color n → E) (x : E) (t : ℤ) : Prop :=
  ∃ a b, tot a + tot b = t ∧ weigh q false a + weigh q true b = x

private theorem rep_add {x y : E} {t u : ℤ} (h : Rep q x t) (g : Rep q y u) :
    Rep q (x + y) (t + u) := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  obtain ⟨c, d, rfl, rfl⟩ := g
  refine ⟨fun i => a i + c i, fun i => b i + d i, ?_, ?_⟩
  · simp only [tot, Finset.sum_add_distrib]
    ac_rfl
  · simp only [weigh, Int.cast_add, add_smul, Finset.sum_add_distrib]
    ac_rfl

private theorem rep_neg {x : E} {t : ℤ} (h : Rep q x t) : Rep q (-x) (-t) := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  refine ⟨fun i => -a i, fun i => -b i, ?_, ?_⟩
  · simp only [tot, Finset.sum_neg_distrib, neg_add]
  · simp only [weigh, Int.cast_neg, neg_smul, Finset.sum_neg_distrib, neg_add]

private theorem rep_vertex (q : Color n → E) (i : Color n) : Rep q (q i) 1 := by
  rcases i with ⟨p, i⟩
  cases p
  · refine ⟨fun j => if j = i then 1 else 0, fun _ => 0, ?_, ?_⟩ <;>
      simp [tot, weigh, ite_smul]
  · refine ⟨fun _ => 0, fun j => if j = i then 1 else 0, ?_, ?_⟩ <;>
      simp [tot, weigh, ite_smul]

private theorem rep_period {x : E} (hx : x ∈ period q) : Rep q x 0 := by
  unfold period at hx
  refine AddSubgroup.closure_induction (p := fun y _ => Rep q y 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    simpa [sub_eq_add_neg] using rep_add (rep_vertex q i) (rep_neg (rep_vertex q j))
  · exact ⟨fun _ => 0, fun _ => 0, by simp [tot], by simp [weigh]⟩
  · intro x y _ _ h g
    simpa using rep_add h g
  · intro x _ h
    simpa using rep_neg h

private theorem weigh_row (hn : 1 < n) (hq : Gram q) (p : Bool) (a : Fin n → ℤ)
    (i : Fin n) :
    ((n : ℝ) - 1) * ⟪q (p, i), weigh q p a⟫_ℝ = n * (a i : ℝ) - tot a := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have h (j : Fin n) :
      ((n : ℝ) - 1) * ⟪q (p, i), q (p, j)⟫_ℝ = (if j = i then (n : ℝ) else 0) - 1 := by
    rw [hq _ _]
    by_cases he : j = i
    · subst j
      simp
    · have hij : (p, i) ≠ (p, j) := fun e => he (congrArg Prod.snd e.symm)
      rw [if_neg hij, if_pos rfl, if_neg he, mul_comm,
        div_mul_cancel₀ _ (sub_pos.mpr hn').ne', zero_sub]
  unfold weigh
  rw [inner_sum, Finset.mul_sum]
  calc
    _ = ∑ j, ((if j = i then (n : ℝ) * (a i : ℝ) else 0) - (a j : ℝ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_right, mul_left_comm, h]
      by_cases he : j = i
      · subst j
        rw [if_pos rfl, if_pos rfl]
        ring
      · rw [if_neg he, if_neg he]
        ring
    _ = _ := by simp [tot, Finset.sum_sub_distrib]

private theorem weigh_sq (hn : 1 < n) (hq : Gram q) (p : Bool) (a : Fin n → ℤ) :
    ((n : ℝ) - 1) * ‖weigh q p a‖ ^ 2 =
      (n : ℝ) * (mass a : ℝ) - (tot a : ℝ) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change ((n : ℝ) - 1) * ⟪∑ i, (a i : ℝ) • q (p, i), weigh q p a⟫_ℝ = _
  rw [sum_inner, Finset.mul_sum]
  calc
    _ = ∑ i, ((n : ℝ) * (a i : ℝ) ^ 2 - (a i : ℝ) * (tot a : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left, mul_left_comm, weigh_row hn hq]
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, mass, tot,
        Int.cast_sum, Int.cast_mul, sq]

private theorem half_sum_zero (hn : 1 < n) (hq : Gram q) (p : Bool) :
    ∑ i, q (p, i) = 0 := by
  have h := weigh_sq hn hq p (fun _ => 1)
  simp [mass, tot, weigh] at h
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply mul_left_cancel₀ (sub_pos.mpr hn').ne'
  rw [mul_zero]
  nlinarith only [h]

private theorem reduce_half (hn : 1 < n) (hq : Gram q) (p : Bool) (a : Fin n → ℤ) :
    ∃ b : Fin n → ℤ, ∃ k : ℤ, weigh q p b = weigh q p a ∧
      tot b = tot a - (n : ℤ) * k ∧ -1 ≤ tot b ∧ tot b ≤ (n : ℤ) - 2 := by
  let k := (tot a + 1) / (n : ℤ)
  let b := fun i => a i - k
  have ht : tot b = tot a - (n : ℤ) * k := by
    simp [b, tot, Finset.sum_sub_distrib]
  refine ⟨b, k, ?_, ht, ?_⟩
  · simp [weigh, b, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, half_sum_zero hn hq]
  · have hn' : 0 < (n : ℤ) := by omega
    have h0 := Int.emod_nonneg (tot a + 1) hn'.ne'
    have h1 := Int.emod_lt_of_pos (tot a + 1) hn'
    have he := Int.emod_add_mul_ediv (tot a + 1) (n : ℤ)
    dsimp only [k] at ht
    omega

private theorem norm_formula (hn : 1 < n) (hq : Gram q) (a b : Fin n → ℤ) :
    ((n : ℝ) - 1) * ‖weigh q false a + weigh q true b‖ ^ 2 =
      (n : ℝ) * ((mass a : ℝ) + (mass b : ℝ)) - (tot a : ℝ) ^ 2 - (tot b : ℝ) ^ 2 := by
  have hp : ⟪weigh q false a, weigh q true b⟫_ℝ = 0 := by
    unfold Gram at hq
    simp [weigh, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hq]
  rw [norm_add_sq_real, hp]
  linarith only [weigh_sq hn hq false a, weigh_sq hn hq true b]

private theorem reduced_rep (hn : 1 < n) (hq : Gram q) {x : E} {t : ℤ} (hx : Rep q x t) :
    ∃ a b : Fin n → ℤ, ∃ k : ℤ, weigh q false a + weigh q true b = x ∧
      tot a + tot b = t - (n : ℤ) * k ∧
      -1 ≤ tot a ∧ tot a ≤ (n : ℤ) - 2 ∧ -1 ≤ tot b ∧ tot b ≤ (n : ℤ) - 2 := by
  obtain ⟨a, b, hab, hx⟩ := hx
  obtain ⟨c, k, hc, hct, hcl, hcu⟩ := reduce_half hn hq false a
  obtain ⟨d, l, hd, hdt, hdl, hdu⟩ := reduce_half hn hq true b
  refine ⟨c, d, k + l, by rw [hc, hd, hx], ?_, hcl, hcu, hdl, hdu⟩
  rw [hct, hdt, ← hab]
  ring

private theorem mass_zero {a : Fin n → ℤ} (ha : mass a = 0) : ∀ i, a i = 0 := by
  have h : ∀ i ∈ Finset.univ, a i ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i))).mp ha
  exact fun i => sq_eq_zero_iff.mp (h i (Finset.mem_univ _))

private theorem mass_one {a : Fin n → ℤ} (ha : mass a = 1) :
    ∃ i, (tot a = 1 ∨ tot a = -1) ∧ a i = tot a ∧ ∀ j, j ≠ i → a j = 0 := by
  have hn : ∃ i, a i ≠ 0 := by
    by_contra! h
    simp [mass, h] at ha
  obtain ⟨i, hi⟩ := hn
  have hle (j : Fin n) (_ : j ∈ Finset.univ) :
      (if j = i then (1 : ℤ) else 0) ≤ a j ^ 2 := by
    by_cases he : j = i
    · subst j
      rw [if_pos rfl]
      have hp : 0 < a i ^ 2 := sq_pos_of_ne_zero hi
      omega
    · rw [if_neg he]
      exact sq_nonneg _
  have hs : (∑ j : Fin n, if j = i then (1 : ℤ) else 0) = ∑ j, a j ^ 2 := by
    simpa [mass] using ha.symm
  have hh := (Finset.sum_eq_sum_iff_of_le hle).mp hs
  have hz (j : Fin n) (hj : j ≠ i) : a j = 0 := by
    apply sq_eq_zero_iff.mp
    simpa [hj] using (hh j (Finset.mem_univ _)).symm
  have ht : tot a = a i := by
    unfold tot
    exact Finset.sum_eq_single i (fun j _ hj => hz j hj) (by simp)
  have his : a i ^ 2 = 1 := by simpa using (hh i (Finset.mem_univ _)).symm
  refine ⟨i, ?_, ht.symm, hz⟩
  rw [ht]
  have hmul : (a i - 1) * (a i + 1) = 0 := by nlinarith only [his]
  rcases mul_eq_zero.mp hmul with h | h <;> omega

private theorem weigh_zero (q : Color n → E) (p : Bool) {a : Fin n → ℤ} (ha : mass a = 0) :
    weigh q p a = 0 := by
  simp [weigh, mass_zero ha]

private theorem weigh_one (q : Color n → E) (p : Bool) {a : Fin n → ℤ} (ha : mass a = 1) :
    ∃ i, weigh q p a = (tot a : ℝ) • q (p, i) := by
  obtain ⟨i, _, hi, hz⟩ := mass_one ha
  refine ⟨i, ?_⟩
  unfold weigh
  rw [Finset.sum_eq_single i]
  · rw [hi]
  · intro j _ hj
    simp [hz j hj]
  · simp

private def Possible (r a : ℤ) : Prop :=
  (a = 0 ∧ r = 0) ∨ (a = 1 ∧ (r = 1 ∨ r = -1)) ∨ 2 ≤ a

private theorem possible_mass (a : Fin n → ℤ) : Possible (tot a) (mass a) := by
  have ha : 0 ≤ mass a := Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
  by_cases h0 : mass a = 0
  · exact Or.inl ⟨h0, by simp [tot, mass_zero h0]⟩
  by_cases h1 : mass a = 1
  · obtain ⟨_, ht, _⟩ := mass_one h1
    exact Or.inr (Or.inl ⟨h1, ht⟩)
  exact Or.inr (Or.inr (by omega))

private theorem period_arith {m a b r s k : ℤ} (hm : m = 3 ∨ m = 4)
    (ha : Possible r a) (hb : Possible s b) (ht : r + s = 0 - m * k)
    (hrl : -1 ≤ r) (hru : r ≤ m - 2) (hsl : -1 ≤ s) (hsu : s ≤ m - 2)
    (hx : m * (a + b) - r ^ 2 - s ^ 2 < 2 * (m - 1)) :
    a = 0 ∧ b = 0 := by
  have hc : (r = 0 ∧ s = 0) ∨ (r = -1 ∧ s = 1) ∨ (r = 1 ∧ s = -1) ∨
      (m = 4 ∧ r = 2 ∧ s = 2) := by
    rcases hm with rfl | rfl <;> omega
  unfold Possible at ha hb
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, rfl, rfl⟩ <;>
    rcases hm with rfl | rfl <;> norm_num at hx <;> omega

private theorem coset_arith {m a b r s k : ℤ} (hm : m = 3 ∨ m = 4)
    (ha : Possible r a) (hb : Possible s b) (ht : r + s = 1 - m * k)
    (hrl : -1 ≤ r) (hru : r ≤ m - 2) (hsl : -1 ≤ s) (hsu : s ≤ m - 2)
    (hx : 3 * (m * (a + b) - r ^ 2 - s ^ 2) < 7 * (m - 1)) :
    (r = 1 ∧ a = 1 ∧ b = 0) ∨ (s = 1 ∧ b = 1 ∧ a = 0) ∨
      (m = 3 ∧ r = -1 ∧ s = -1 ∧ a = 1 ∧ b = 1) := by
  have hc : (r = 1 ∧ s = 0) ∨ (r = 0 ∧ s = 1) ∨ (r = -1 ∧ s = 2) ∨
      (r = 2 ∧ s = -1) ∨ (m = 3 ∧ r = -1 ∧ s = -1) := by
    rcases hm with rfl | rfl <;> omega
  unfold Possible at ha hb
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, rfl, rfl⟩ <;>
    rcases hm with rfl | rfl <;> norm_num at hx <;> omega

/-- Nonzero period vectors have squared length at least two. -/
theorem period_gap (hn : n = 3 ∨ n = 4) (hq : Gram q) {x : E}
    (hx : x ∈ period q) (hne : x ≠ 0) : 2 ≤ ‖x‖ ^ 2 := by
  have hn' : 1 < n := by omega
  have hm : (n : ℤ) = 3 ∨ (n : ℤ) = 4 := by omega
  have hnR : 1 < (n : ℝ) := by exact_mod_cast hn'
  obtain ⟨a, b, k, he, ht, hrl, hru, hsl, hsu⟩ := reduced_rep hn' hq (rep_period hx)
  by_contra! hs
  have hf := norm_formula hn' hq a b
  rw [he] at hf
  have hi : (n : ℤ) * (mass a + mass b) - tot a ^ 2 - tot b ^ 2 < 2 * ((n : ℤ) - 1) := by
    have h := mul_lt_mul_of_pos_left hs (sub_pos.mpr hnR)
    rw [hf, mul_comm ((n : ℝ) - 1) 2] at h
    exact_mod_cast h
  obtain ⟨ha, hb⟩ := period_arith hm (possible_mass a) (possible_mass b) ht hrl hru hsl hsu hi
  rw [weigh_zero q false ha, weigh_zero q true hb, zero_add] at he
  exact hne he.symm

variable [NeZero n]

/-- Below squared length 7/3, the only nongenerators in the opposite coset
are sums of two negative vertices, one in each triangle. -/
theorem coset_gap_strong (hn : n = 3 ∨ n = 4) (hq : Gram q) {x : E}
    (hx : x - q (base n) ∈ period q) :
    (∃ i, x = q i) ∨ (n = 3 ∧ ∃ i j : Fin n, x = -q (false, i) + -q (true, j)) ∨
      7 / 3 ≤ ‖x‖ ^ 2 := by
  have hn' : 1 < n := by omega
  have hm : (n : ℤ) = 3 ∨ (n : ℤ) = 4 := by omega
  have hnR : 1 < (n : ℝ) := by exact_mod_cast hn'
  have hrep : Rep q x 1 := by
    simpa only [sub_add_cancel, zero_add] using rep_add (rep_period hx) (rep_vertex q (base n))
  obtain ⟨a, b, k, he, ht, hrl, hru, hsl, hsu⟩ := reduced_rep hn' hq hrep
  by_cases hs : 7 / 3 ≤ ‖x‖ ^ 2
  · exact Or.inr (Or.inr hs)
  have hf := norm_formula hn' hq a b
  rw [he] at hf
  have hi : 3 * ((n : ℤ) * (mass a + mass b) - tot a ^ 2 - tot b ^ 2) < 7 * ((n : ℤ) - 1) := by
    have h := mul_lt_mul_of_pos_left (lt_of_not_ge hs) (sub_pos.mpr hnR)
    have hh : 3 * ((n : ℝ) * ((mass a : ℝ) + (mass b : ℝ)) -
        (tot a : ℝ) ^ 2 - (tot b : ℝ) ^ 2) < 7 * ((n : ℝ) - 1) := by
      linarith only [h, hf]
    exact_mod_cast hh
  rcases coset_arith hm (possible_mass a) (possible_mass b) ht hrl hru hsl hsu hi with
    ⟨hr, ha, hb⟩ | ⟨hs', hb, ha⟩ | ⟨hn3, hr, hs', ha, hb⟩
  · obtain ⟨i, hi⟩ := weigh_one q false ha
    exact Or.inl ⟨(false, i), by simpa [hi, hr, weigh_zero q true hb] using he.symm⟩
  · obtain ⟨i, hi⟩ := weigh_one q true hb
    exact Or.inl ⟨(true, i), by simpa [hi, hs', weigh_zero q false ha] using he.symm⟩
  · obtain ⟨i, hi⟩ := weigh_one q false ha
    obtain ⟨j, hj⟩ := weigh_one q true hb
    exact Or.inr (Or.inl ⟨by omega, i, j, by simpa [hi, hj, hr, hs'] using he.symm⟩)

/-- In the opposite coset only simplex vertices can be shorter than √2. -/
theorem coset_gap (hn : n = 3 ∨ n = 4) (hq : Gram q) {x : E}
    (hx : x - q (base n) ∈ period q) : (∃ i, x = q i) ∨ 2 ≤ ‖x‖ ^ 2 := by
  rcases coset_gap_strong hn hq hx with h | ⟨_, i, j, rfl⟩ | h
  · exact Or.inl h
  · right
    rw [norm_add_sq_real, norm_neg, norm_neg, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_neg_neg, hq _ _, hq _ _, hq _ _]
    norm_num
  · exact Or.inr (by linarith only [h])

end Virial.Crystal
