import Virial.RandomBaseline

noncomputable section
namespace Virial.RandomMatching
open Margin

/-! Matching upper bounds in the range k² < n. -/

open Filter Topology

private lemma logStep_upper (m : ℕ) {a b c : ℝ}
    (hc : (m : ℝ) < c) (hcb : c ≤ b) (h : b < a) :
    logStep m 0 a - logStep m 0 b ≤ logKernel m 0 c * (a-b) := by
  have hb : ((0 : ℕ) : ℝ) + m < b := by push_cast; linarith
  have hcont : ContinuousOn (logStep m 0) (Set.Icc b a) := by
    intro x hx
    exact (logStep_deriv m 0 (hb.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨x, hx, heq⟩ := exists_hasDerivAt_eq_slope (logStep m 0) (logKernel m 0)
    h hcont (fun y hy => logStep_deriv m 0 (hb.trans hy.1))
  rw [← div_le_iff₀ (sub_pos.mpr h), ← heq]
  have hcx := hcb.trans hx.1.le
  unfold logKernel
  refine div_le_div_of_nonneg_left (by positivity) ?_ ?_
  · exact descPochhammer_pos (by push_cast; linarith)
  · exact (monotoneOn_descPochhammer_eval (S := ℝ) (m+1))
      (by rw [Set.mem_Ici]; push_cast; linarith)
      (by rw [Set.mem_Ici]; push_cast; linarith)
      (sub_le_sub_right hcx ((0 : ℕ) : ℝ))

/-- A single Bernoulli estimate works for lengths k and k-1 and both ambient sizes. -/
private lemma margin_desc_lower {n k M j : ℕ} (hn : 0 < n) (hj : j ≤ k)
    (hk : k ≤ n) (hM : n ≤ M) :
    (1 - (k : ℝ)^2 / n) * (M : ℝ)^j ≤ ((M-1).descFactorial j : ℝ) := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq : 0 < (M : ℝ) := Nat.cast_pos.mpr (hn.trans_le hM)
  have hu : (k : ℝ) / M ≤ 1 := (div_le_one hq).mpr (Nat.cast_le.mpr (hk.trans hM))
  have hf : (j : ℝ) * k / M ≤ (k : ℝ)^2 / n := by
    rw [sq]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (Nat.cast_nonneg k)) hq.le).trans
      (div_le_div_of_nonneg_left (by positivity) hp (Nat.cast_le.mpr hM))
  have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -((k : ℝ) / M)) j
  calc
    _ ≤ (1 + (j : ℝ) * (-((k : ℝ) / M))) * (M : ℝ)^j := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [mul_neg, ← mul_div_assoc, ← sub_eq_add_neg]
      exact sub_le_sub_left hf _
    _ ≤ (1 + -((k : ℝ) / M))^j * (M : ℝ)^j :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = ((M : ℝ) - k)^j := by
      rw [← mul_pow, add_mul, one_mul, neg_mul, div_mul_cancel₀ _ hq.ne', sub_eq_add_neg]
    _ ≤ _ := by
      rw [← Nat.cast_sub (hk.trans hM)]
      exact_mod_cast (Nat.pow_le_pow_left (show M-k ≤ (M-1)+1-j by omega) j).trans
        (Nat.pow_sub_le_descFactorial (M-1) j)

private lemma margin_choose_bounds {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (1 - (k : ℝ)^2 / n) * ((n : ℝ)^k / k.factorial) ≤ (n.choose k : ℝ) ∧
      (n.choose k : ℝ) ≤ (n : ℝ)^k / k.factorial := by
  have hf : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hlo : (1 - (k : ℝ)^2 / n) * (n : ℝ)^k ≤ (n.descFactorial k : ℝ) :=
    (margin_desc_lower hn le_rfl hk le_rfl).trans
      (by exact_mod_cast Nat.descFactorial_le k (Nat.sub_le n 1))
  have hup : (n.descFactorial k : ℝ) ≤ (n : ℝ)^k := by
    exact_mod_cast Nat.descFactorial_le_pow n k
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hlo hup
  rw [← mul_div_assoc, div_le_iff₀ hf, le_div_iff₀ hf, mul_comm (n.choose k : ℝ)]
  exact ⟨hlo, hup⟩

private lemma margin_component {n k m M : ℕ} {t : ℝ}
    (hm : m+1 ≤ k) (hkn : k^2 < n) (hM : n ≤ M) (ht : 0 < t) (ht' : t ≤ 1) :
    (1 - (k : ℝ)^2/n) * ((n : ℝ)^k / k.factorial *
        ((m.factorial : ℝ) / (M : ℝ)^(m+1) * t)) ≤
      (n.choose k : ℝ) * (logStep m 0 M - logStep m 0 ((M : ℝ)-t)) ∧
    (n.choose k : ℝ) * (logStep m 0 M - logStep m 0 ((M : ℝ)-t)) ≤
      ((n : ℝ)^k / k.factorial * ((m.factorial : ℝ) / (M : ℝ)^(m+1) * t)) /
        (1 - (k : ℝ)^2/n) := by
  have hn : 0 < n := by omega
  have hk : k < n := by
    rw [sq] at hkn
    exact (Nat.le_mul_of_pos_right k (by omega)).trans_lt hkn
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr (hn.trans_le hM)
  have hu : 0 < 1 - (k : ℝ)^2/n := by
    rw [sub_pos, div_lt_one hnr]
    exact_mod_cast hkn
  have hc : (m : ℝ) < ((M-1 : ℕ) : ℝ) := by exact_mod_cast (show m < M-1 by omega)
  have hcb : ((M-1 : ℕ) : ℝ) ≤ (M : ℝ)-t := by
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    linarith
  have hl := logStep_bound m 0 (a := (M : ℝ)) (b := (M : ℝ)-t)
    (by push_cast; linarith) (by linarith)
  have hh := logStep_upper m (a := (M : ℝ)) hc hcb (by linarith)
  rw [sub_sub_cancel] at hl hh
  have hlow := (mul_le_mul_of_nonneg_right (logKernel_power m 0 M (by omega)) ht.le).trans hl
  have hker : logKernel m 0 ((M-1 : ℕ) : ℝ) ≤
      (m.factorial : ℝ) / ((1 - (k : ℝ)^2/n) * (M : ℝ)^(m+1)) := by
    rw [logKernel_nat m 0 (M-1) (Nat.zero_le _), Nat.sub_zero]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hu (pow_pos hMr _))
      (margin_desc_lower hn hm hk.le hM)
  have hhigh := hh.trans (mul_le_mul_of_nonneg_right hker ht.le)
  obtain ⟨h₁,h₂⟩ := margin_choose_bounds hn hk.le
  have hf : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  constructor
  · rw [← mul_assoc]
    exact mul_le_mul h₁ hlow (by positivity) (by positivity)
  · refine (mul_le_mul h₂ hhigh (le_trans (by positivity) hlow) (by positivity)).trans_eq ?_
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

private lemma single_margin_sandwich {n r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) (hkn : k^2 < n) :
    (1 - (k : ℝ)^2/n) * ((n : ℝ) / ((r : ℝ)^(k-1)*k*((k : ℝ)-1))) ≤
      (n.choose k : ℝ) * (-diff k (L ((r : ℝ)*n)) 0) ∧
    (n.choose k : ℝ) * (-diff k (L ((r : ℝ)*n)) 0) ≤
      ((n : ℝ) / ((r : ℝ)^(k-1)*k*((k : ℝ)-1))) / (1 - (k : ℝ)^2/n) := by
  obtain ⟨m,rfl⟩ : ∃ m, k = m+2 := ⟨k-2,by omega⟩
  have hN := Nat.le_mul_of_pos_left n hr
  have h := margin_component (m := m) (by omega) hkn hN (t := 1) one_pos le_rfl
  have hf : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have ht : (n : ℝ)^(m+2) / (m+2).factorial *
        ((m.factorial : ℝ) / ((r : ℝ)*n)^(m+1) * 1) =
      (n : ℝ) / ((r : ℝ)^(m+2-1)*↑(m+2)*((↑(m+2) : ℝ)-1)) := by
    rw [show m+2-1 = m+1 by omega, Nat.factorial_succ (m+1), Nat.factorial_succ m,
      Nat.cast_mul, Nat.cast_mul, pow_succ (n : ℝ) (m+1), mul_pow,
      show (↑(m+2) : ℝ)-1 = (↑(m+1) : ℝ) by push_cast; ring]
    field_simp <;> ring
  have he : -diff (m+2) (L ((r : ℝ)*n)) 0 =
      logStep m 0 ((r : ℝ)*n) - logStep m 0 ((r : ℝ)*n-1) := by
    change -logStep (m+1) 0 ((r : ℝ)*n) = _
    rw [logStep_succ, logStep_shift, neg_sub]
  rw [Nat.cast_mul, ht] at h
  rw [he]
  exact h

private lemma half_margin_sandwich {n k : ℕ} (hk : 2 ≤ k) (hkn : k^2 < n) :
    (1 - (k : ℝ)^2/n) * (1 / (2*(k : ℝ))) ≤
      (n.choose k : ℝ) * (diff k (L n) 0 - diff k (L ((n : ℝ)-1/2)) 0) ∧
    (n.choose k : ℝ) * (diff k (L n) 0 - diff k (L ((n : ℝ)-1/2)) 0) ≤
      (1 / (2*(k : ℝ))) / (1 - (k : ℝ)^2/n) := by
  obtain ⟨m,rfl⟩ : ∃ m, k = m+2 := ⟨k-2,by omega⟩
  have h := margin_component (m := m+1) le_rfl hkn le_rfl
    (t := 1/2) (by norm_num) (by norm_num)
  have hf : (0 : ℝ) < (m+1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht : (n : ℝ)^(m+2) / (m+2).factorial *
      (((m+1).factorial : ℝ)/(n : ℝ)^(m+2)*(1/2)) = 1/(2*(↑(m+2) : ℝ)) := by
    rw [Nat.factorial_succ (m+1), Nat.cast_mul]
    field_simp <;> ring
  rw [ht] at h
  exact h

/-- Uniform relative control on the graph margin on the range k² < n. -/
theorem scaled_graph_sandwich {n r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) (hkn : k^2 < n) :
    let u := (k : ℝ)^2/n
    let d := 1 / (2*(k : ℝ)) + (n : ℝ) / ((r : ℝ)^(k-1)*k*((k : ℝ)-1))
    (1-u)*d ≤ coeff n (dRef n r) k ∧ coeff n (dRef n r) k ≤ d/(1-u) := by
  dsimp only
  obtain ⟨hl,hu⟩ := half_margin_sandwich hk hkn
  obtain ⟨hl',hu'⟩ := single_margin_sandwich (r := r) (by omega) hk hkn
  have he : coeff n (dRef n r) k =
      (n.choose k : ℝ) * (diff k (L n) 0 - diff k (L ((n : ℝ)-1/2)) 0) +
      (n.choose k : ℝ) * (-diff k (L ((r : ℝ)*n)) 0) := by
    simp only [coeff, dRef, diff_sub]
    ring
  rw [he, mul_add, add_div]
  exact ⟨add_le_add hl hl', add_le_add hu hu'⟩

private lemma margin_limit_of_sandwich {k : ℕ} {d F : ℕ → ℝ} {a : ℝ}
    (h : ∀ n : ℕ, k^2 < n → (1 - (k : ℝ)^2/n) * d n ≤ F n ∧
      F n ≤ d n / (1 - (k : ℝ)^2/n))
    (hd : Tendsto (fun n : ℕ => d n / n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => F n / n) atTop (𝓝 a) := by
  have hu : Tendsto (fun n : ℕ => 1 - (k : ℝ)^2/n) atTop (𝓝 1) := by
    have he : Tendsto (fun n : ℕ => (k : ℝ)^2/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub he
  have hl : Tendsto (fun n : ℕ => (1 - (k : ℝ)^2/n) * (d n/n)) atTop (𝓝 a) := by
    simpa only [one_mul] using hu.mul hd
  have hh : Tendsto (fun n : ℕ => (d n/n) / (1 - (k : ℝ)^2/n)) atTop (𝓝 a) := by
    simpa only [div_one] using hd.div hu one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh ?_ ?_
  · filter_upwards [eventually_gt_atTop (k^2)] with n hn
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h n hn).1 (Nat.cast_nonneg n)
  · filter_upwards [eventually_gt_atTop (k^2)] with n hn
    rw [div_right_comm (d n)]
    exact div_le_div_of_nonneg_right (h n hn).2 (Nat.cast_nonneg n)

private lemma margin_leading_limit (b : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ)/b)/n) atTop (𝓝 (1/b)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [div_right_comm, div_self (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne']

theorem scaled_graph_limit {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => coeff n (dRef n r) k / n) atTop
      (𝓝 (1 / ((r : ℝ)^(k-1)*k*((k : ℝ)-1)))) := by
  refine margin_limit_of_sandwich (k := k)
    (d := fun n => 1 / (2*(k : ℝ)) + (n : ℝ)/((r : ℝ)^(k-1)*k*((k : ℝ)-1)))
    (F := fun n => coeff n (dRef n r) k) (fun _ hn => scaled_graph_sandwich hr hk hn) ?_
  have h : Tendsto (fun n : ℕ => (1/(2*(k : ℝ))) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [add_div, zero_add] using
    h.add (margin_leading_limit ((r : ℝ)^(k-1)*k*((k : ℝ)-1)))

private theorem scaled_single_limit {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => ((n.choose k : ℝ) * (-diff k (L ((r : ℝ)*n)) 0)) / n)
      atTop (𝓝 (1 / ((r : ℝ)^(k-1)*k*((k : ℝ)-1)))) :=
  margin_limit_of_sandwich (k := k)
    (d := fun n => (n : ℝ)/((r : ℝ)^(k-1)*k*((k : ℝ)-1)))
    (F := fun n => (n.choose k : ℝ) * (-diff k (L ((r : ℝ)*n)) 0))
    (fun _ hn => single_margin_sandwich hr hk hn) (margin_leading_limit _)

theorem scaled_virial_limit {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => coeff n (uRef n r) k / n) atTop
      (𝓝 ((2 - 1/(r : ℝ)^(k-1)) / ((k : ℝ)*((k : ℝ)-1)))) := by
  have h := ((scaled_single_limit (r := 1) le_rfl hk).const_mul (2 : ℝ)).sub
    (scaled_single_limit (r := r) (by omega) hk)
  simp only [Nat.cast_one, one_mul, one_pow] at h
  have he : 2 * (1 / ((k : ℝ)*((k : ℝ)-1))) - 1 / ((r : ℝ)^(k-1)*k*((k : ℝ)-1)) =
      (2 - 1/(r : ℝ)^(k-1)) / ((k : ℝ)*((k : ℝ)-1)) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards with n
  simp only [coeff, uRef, diff_add, diff_mul]
  ring

end Virial.RandomMatching
