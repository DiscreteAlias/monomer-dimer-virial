import Virial.RandomBicycleStencil

/-! A contractive absolute recurrence after the large root is removed. -/
noncomputable section
namespace Virial.RandomMatching.Bicycle.Slot

def stable (d : Seq) (n : ℕ) :=
  (16777216*small) * d (n+0) +
  (-262144*c*small - 11272192*small - 16777216) * d (n+1) +
  (176128*c*small + 262144*c - 4517888*small + 11272192) * d (n+2) +
  (74688*c*small - 176128*c - 826368*small + 4517888) * d (n+3) +
  (10160*c*small - 74688*c - 138112*small + 826368) * d (n+4) +
  (991*c*small - 10160*c - 20144*small + 138112) * d (n+5) +
  (156*c*small - 991*c - 2271*small + 20144) * d (n+6) +
  (20*c*small - 156*c - 220*small + 2271) * d (n+7) +
  (c*small - 20*c - 20*small + 220) * d (n+8) +
  (20-c-small) * d (n+9)

theorem stable_eq (s : Seq) (n : ℕ) (h : stencil s n = 0) :
    diff s (n+10) = -stable (diff s) n := by
  have hh (d : Seq) :
      fourth (second (third (first d))) n = d (n+10) + stable d n := by
    simp only [fourth,second,third,first,stable,Nat.add_assoc,Nat.add_zero]
    ring
  rw [← factorization,hh] at h
  exact eq_neg_of_add_eq_zero_left h

set_option maxHeartbeats 800000 in
theorem stable_bound (d : Seq) (n : ℕ) (h : ∀ i < 10, |d (n+i)| ≤ 65536 * 32^(n+i)) :
    |stable d n| ≤ 65536 * 32^(n+10) := by
  obtain ⟨hc,hc'⟩ := c_bounds
  obtain ⟨hs,hs'⟩ := small_bounds
  have hcs : 0 ≤ c*small := by positivity
  have hcs' : c*small ≤ 12 := by nlinarith
  have h0 : |16777216*small| ≤ 33554432 := by rw [abs_le]; constructor <;> linarith only [hc,hc',hs,hs',hcs,hcs']
  have p0 := (abs_mul (16777216*small) (d (n+0))).le.trans
    (mul_le_mul h0 (h 0 (by decide)) (abs_nonneg _) (by norm_num))
  have h1 : |-262144*c*small - 11272192*small - 16777216| ≤ 42467328 := by rw [abs_le]; constructor <;> linarith only [hc,hc',hs,hs',hcs,hcs']
  have p1 := (abs_mul (-262144*c*small - 11272192*small - 16777216) (d (n+1))).le.trans
    (mul_le_mul h1 (h 1 (by decide)) (abs_nonneg _) (by norm_num))
  have h2 : |176128*c*small + 262144*c - 4517888*small + 11272192| ≤ 14958592 := by rw [abs_le]; constructor <;> linarith only [hc,hc',hs,hs',hcs,hcs']
  have p2 := (abs_mul (176128*c*small + 262144*c - 4517888*small + 11272192) (d (n+2))).le.trans
    (mul_le_mul h2 (h 2 (by decide)) (abs_nonneg _) (by norm_num))
  have h3 : |74688*c*small - 176128*c - 826368*small + 4517888| ≤ 4533504 := by rw [abs_le]; constructor <;> linarith only [hc,hc',hs,hs',hcs,hcs']
  have p3 := (abs_mul (74688*c*small - 176128*c - 826368*small + 4517888) (d (n+3))).le.trans
    (mul_le_mul h3 (h 3 (by decide)) (abs_nonneg _) (by norm_num))
  have h4 : |10160*c*small - 74688*c - 138112*small + 826368| ≤ 574848 := by rw [abs_le]; constructor <;> linarith only [hc,hc',hs,hs',hcs,hcs']
  have p4 := (abs_mul (10160*c*small - 74688*c - 138112*small + 826368) (d (n+4))).le.trans
    (mul_le_mul h4 (h 4 (by decide)) (abs_nonneg _) (by norm_num))
  have h5 : |991*c*small - 10160*c - 20144*small + 138112| ≤ 99204 := by rw [abs_le]; constructor <;> linarith only [hc,hc',hs,hs',hcs,hcs']
  have p5 := (abs_mul (991*c*small - 10160*c - 20144*small + 138112) (d (n+5))).le.trans
    (mul_le_mul h5 (h 5 (by decide)) (abs_nonneg _) (by norm_num))
  have h6 : |156*c*small - 991*c - 2271*small + 20144| ≤ 17061 := by rw [abs_le]; constructor <;> linarith only [hc,hc',hs,hs',hcs,hcs']
  have p6 := (abs_mul (156*c*small - 991*c - 2271*small + 20144) (d (n+6))).le.trans
    (mul_le_mul h6 (h 6 (by decide)) (abs_nonneg _) (by norm_num))
  have h7 : |20*c*small - 156*c - 220*small + 2271| ≤ 1731 := by rw [abs_le]; constructor <;> linarith only [hc,hc',hs,hs',hcs,hcs']
  have p7 := (abs_mul (20*c*small - 156*c - 220*small + 2271) (d (n+7))).le.trans
    (mul_le_mul h7 (h 7 (by decide)) (abs_nonneg _) (by norm_num))
  have h8 : |c*small - 20*c - 20*small + 220| ≤ 132 := by rw [abs_le]; constructor <;> linarith only [hc,hc',hs,hs',hcs,hcs']
  have p8 := (abs_mul (c*small - 20*c - 20*small + 220) (d (n+8))).le.trans
    (mul_le_mul h8 (h 8 (by decide)) (abs_nonneg _) (by norm_num))
  have h9 : |20-c-small| ≤ 15 := by rw [abs_le]; constructor <;> linarith only [hc,hc',hs,hs',hcs,hcs']
  have p9 := (abs_mul (20-c-small) (d (n+9))).le.trans
    (mul_le_mul h9 (h 9 (by decide)) (abs_nonneg _) (by norm_num))
  unfold stable
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (p0) p1)) p2)) p3)) p4)) p5)) p6)) p7)) p8)) p9)).trans ?_
  simp only [pow_add]
  linarith only [show (0:ℝ) ≤ 32^n by positivity]

end Virial.RandomMatching.Bicycle.Slot
