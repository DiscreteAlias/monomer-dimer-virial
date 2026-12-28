import Virial.RandomCircuitOverlap
import Virial.RandomExcessControl
import Virial.RandomHit

/-!
# Expected number of distinct overlapping circuit pairs

Each unit of excess gives two extra half-edges. Weight each extra
half-edge by 64. The resulting factor 4096 per unit of excess absorbs
all pair multiplicities. The two sides separate in the uniform pairing
average. The geometric ratio for the occupied-row layers therefore
increases by a constant factor independent of the cutoff.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Overlap

variable {n r e a : ℕ}

def scale (e j : ℕ) : ℝ := 64^(e-2*j)

def scaledLoss (n r e : ℕ) : ℝ := 4096 * Excess.loss n r e

def row (n r e : ℕ) : ℝ :=
  ∑ s ∈ eligibleSets n r e, scale e (occupiedRows s).card

def level (e : ℕ) (p : Pairing n r) : ℝ :=
  ∑ u ∈ exceptionalPairs p e, (2:ℝ)^(12 * excess p u)

theorem scaledLoss_nonneg (n r e : ℕ) : 0 ≤ scaledLoss n r e := by
  unfold scaledLoss Excess.loss
  positivity

private theorem support_size {s : EdgeSet n r} (hs : Eligible s) :
    2 * (occupiedRows s).card ≤ s.card := by
  by_cases h : DoubleRows s
  · exact h.card_eq.ge
  · exact (hs.card_lt h).le

theorem level_eq (e : ℕ) (p : Pairing n r) :
    level e p = (∑ u ∈ eligiblePairs p e,
      scale e (occupiedRows u).card * scale e (occupiedRows (u.image p)).card) -
        (doublePairs p e).card := by
  let f (u : EdgeSet n r) :=
    scale e (occupiedRows u).card * scale e (occupiedRows (u.image p)).card
  have hd : (∑ u ∈ doublePairs p e, f u) = (doublePairs p e).card := by
    calc
      _ = ∑ _u ∈ doublePairs p e, (1:ℝ) := by
        refine sum_congr rfl fun u hu => ?_
        obtain ⟨he,hl,hr⟩ := mem_doublePairs.mp hu
        have hl' := hl.card_eq
        have hr' := hr.card_eq
        rw [card_image_of_injective _ p.injective] at hr'
        simp only [f,scale,show e-2*(occupiedRows u).card = 0 by omega,
          show e-2*(occupiedRows (u.image p)).card = 0 by omega,pow_zero,mul_one]
      _ = _ := by simp
  change level e p = (∑ u ∈ eligiblePairs p e, f u) - _
  rw [← hd, ← sum_sdiff_eq_sub (doublePairs_subset p e)]
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨he,hl,hr⟩ := mem_eligiblePairs.mp (mem_sdiff.mp hu).1
  have hl' := support_size hl
  have hr' := support_size hr
  rw [card_image_of_injective _ p.injective] at hr'
  have hx : 6 * ((e-2*(occupiedRows u).card) + (e-2*(occupiedRows (u.image p)).card)) =
      12 * excess p u := by unfold excess; omega
  unfold f scale
  rw [← pow_add, ← show (2:ℝ)^6 = 64 by norm_num, ← pow_mul, hx]

theorem level_avg (n r e : ℕ) :
    pairAvg (fun p : Pairing n r => level e p) =
      ((row n r e)^2 - ((doubleSets n r e).card:ℝ)^2) / ((n*r).choose e:ℝ) := by
  simp only [level_eq]
  rw [pairAvg_sub, pairAvg_doublePairs, pairAvg_eligible_sum e (fun s t =>
    scale e (occupiedRows s).card * scale e (occupiedRows t).card)]
  simp only [← mul_sum, ← sum_mul, row, sq, sub_div]

theorem row_bound (n r e : ℕ) :
    row n r e ≤ ∑ j ∈ range (e/2+1), scale e j * Excess.block n r e j := by
  simp only [Excess.block,Excess.layer,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨he,hg⟩ := mem_eligibleSets.mp hs
  have h := support_size hg
  have hmem := mem_range_succ_iff.mpr (show (occupiedRows s).card ≤ e/2 by omega)
  simp only [sum_ite_eq, if_pos hmem]
  exact le_mul_of_one_le_right (by unfold scale; positivity) (rowWt_unit hg)

def cap (n r e a : ℕ) := scale e a * Excess.topWeight n r e a

theorem cap_nonneg (n r e a : ℕ) : 0 ≤ cap n r e a :=
  mul_nonneg (by unfold scale; positivity) (Excess.topWeight_nonneg _ _ _ _)

theorem cap_step (hr : 3 ≤ r) (hn : 0 < n) (ha : 2*(a+1) ≤ e) :
    cap n r e a ≤ scaledLoss n r e * cap n r e (a+1) := by
  have he : scale e a = 4096 * scale e (a+1) := by
    rw [scale,scale,show e-2*a = 2 + (e-2*(a+1)) by omega,pow_add]
    norm_num
  unfold cap scaledLoss
  refine (mul_le_mul_of_nonneg_left (Excess.topWeight_step hr hn ha)
    (show 0 ≤ scale e a by unfold scale; positivity)).trans_eq ?_
  rw [he]
  ring

theorem partial_row_bound (hr : 3 ≤ r) (hn : 0 < n)
    (hz : scaledLoss n r e ≤ 1/2) (ha : 2*a ≤ e) :
    ∑ j ∈ range (a+1), scale e j * Excess.block n r e j ≤ 2 * cap n r e a := by
  have hb (j : ℕ) : scale e j * Excess.block n r e j ≤ cap n r e j :=
    mul_le_mul_of_nonneg_left (Excess.block_bound _ _ _ _) (by unfold scale; positivity)
  induction a with
  | zero =>
    rw [sum_range_one]
    linarith only [hb 0,cap_nonneg n r e 0]
  | succ a ih =>
    rw [sum_range_succ]
    have hc := (cap_step hr hn ha).trans
      (mul_le_mul_of_nonneg_right hz (cap_nonneg n r e (a+1)))
    linarith only [ih (by omega),hc,hb (a+1)]

theorem even_row (hr : 3 ≤ r) (hn : 0 < n) (hz : scaledLoss n r e ≤ 1/2)
    (he : e = 2*(e/2)) :
    row n r e ≤ (doubleSets n r e).card + 2 * scaledLoss n r e * doubleLead n r (e/2) := by
  refine (row_bound n r e).trans ?_
  have hl := scaledLoss_nonneg n r e
  have hs : scale e (e/2) = 1 := by rw [scale,show e-2*(e/2) = 0 by omega,pow_zero]
  have hc : cap n r e (e/2) = doubleLead n r (e/2) := by
    rw [cap,hs,one_mul,Excess.topWeight,show e-2*(e/2) = 0 by omega,pow_zero,mul_one]
  rw [sum_range_succ,Excess.even_block he,hs,one_mul,add_comm]
  refine add_le_add le_rfl ?_
  generalize hx : e/2 = b at hc ⊢
  cases b with
  | zero => rw [sum_range_zero]; unfold doubleLead; positivity
  | succ b =>
    have hh := cap_step (a := b) (e := e) hr hn (by omega)
    rw [hc] at hh
    linarith only [partial_row_bound (a := b) hr hn hz (by omega),hh]

theorem odd_row (hr : 3 ≤ r) (hn : 0 < n) (hz : scaledLoss n r e ≤ 1/2)
    (he : e = 2*(e/2)+1) :
    row n r e ≤ 2 * (64 * (doubleLead n r (e/2) * (2 * (e:ℝ) * r))) := by
  have h := partial_row_bound (a := e/2) hr hn hz (by omega)
  rw [cap,scale,Excess.topWeight,show e-2*(e/2) = 1 by omega,pow_one,pow_one] at h
  exact (row_bound n r e).trans h

private theorem even_sq {x d R z : ℝ} (hx : 0 ≤ x) (hd : d ≤ R) (hr : 0 ≤ R)
    (hz : 0 ≤ z) (hz' : z ≤ 1/2) (h : x ≤ d + 2*z*R) :
    x^2 - d^2 ≤ 6*z*R^2 := by
  have hi := pow_le_pow_left₀ hx h 2
  have hj := mul_le_mul_of_nonneg_right hd (show 0 ≤ 4*z*R by positivity)
  have hk := mul_le_mul_of_nonneg_right hz' (show 0 ≤ 4*z*R^2 by positivity)
  linarith only [hi,hj,hk]

theorem level_bound (hr : 3 ≤ r) (hn : 0 < n) (he : e ≤ n)
    (hz : (e:ℝ)^2/n ≤ 1/2) (hu : scaledLoss n r e ≤ 1/2) :
    pairAvg (fun p : Pairing n r => level e p) ≤
      12 * scaledLoss n r e * ((r:ℝ)-1)^e := by
  rw [level_avg]
  let R := doubleLead n r (e/2)
  let C := ((n*r).choose e : ℝ)
  have hx : 0 ≤ row n r e := sum_nonneg fun _ _ => by unfold scale; positivity
  have hl := scaledLoss_nonneg n r e
  have hp : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hq : 0 < (r:ℝ)-1 := by linarith
  have hC : 0 ≤ C := by unfold C; positivity
  by_cases h : e = 2*(e/2)
  · have h₁ := even_sq hx (card_doubleSets_le_doubleLead n r e)
      (by unfold doubleLead; positivity) hl hu (even_row hr hn hu h)
    refine (div_le_div_of_nonneg_right h₁ hC).trans ?_
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (doubleLead_even_bound hr hn he hz h)
      (by positivity : 0 ≤ 6 * scaledLoss n r e)).trans_eq (by ring)
  · have ho : e = 2*(e/2)+1 := by omega
    have h₁ := (sub_le_self ((row n r e)^2)
      (sq_nonneg ((doubleSets n r e).card:ℝ))).trans
        (pow_le_pow_left₀ hx (odd_row hr hn hu ho) 2)
    refine (div_le_div_of_nonneg_right h₁ hC).trans ?_
    calc
      _ = (2 * 64 * (2 * (e:ℝ) * r))^2 * (R^2/C) := by unfold R; ring
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left (doubleLead_odd_bound hr hn he hz ho)
          (sq_nonneg (2 * 64 * (2 * (e:ℝ) * r)))).trans ?_
        calc
          _ = 8 * scaledLoss n r e * ((r:ℝ)-1)^e := by unfold scaledLoss Excess.loss; ring
          _ ≤ _ := by gcongr; norm_num

theorem expected_pairs_bound {i k : ℕ} (hr : 3 ≤ r) (hn : 0 < n) (he : i+k ≤ n)
    (hz : ((i+k:ℕ):ℝ)^2/n ≤ 1/2) (hu : scaledLoss n r (i+k) ≤ 1/2) :
    pairAvg (fun p : Pairing n r => ((pairs p i k).card:ℝ)) ≤
      ((i+k:ℕ)+1:ℝ) * (12 * scaledLoss n r (i+k) * ((r:ℝ)-1)^(i+k)) := by
  refine (pairAvg_mono (fun p : Pairing n r => pairs_bound p i k)).trans ?_
  change pairAvg (fun p : Pairing n r => ∑ e ∈ range (i+k+1), level e p) ≤ _
  rw [pairAvg_sum (range (i+k+1)) (fun e (p : Pairing n r) => level e p)]
  have hp : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hq : 1 ≤ (r:ℝ)-1 := by linarith
  calc
    _ ≤ ∑ _e ∈ range (i+k+1), 12 * scaledLoss n r (i+k) * ((r:ℝ)-1)^(i+k) := by
      refine sum_le_sum fun e hmem => ?_
      have hh := mem_range_succ_iff.mp hmem
      have hl : scaledLoss n r e ≤ scaledLoss n r (i+k) := by
        unfold scaledLoss Excess.loss
        gcongr
      have hz' : (e:ℝ)^2/n ≤ 1/2 := by
        refine le_trans ?_ hz
        gcongr
      refine (level_bound hr hn (hh.trans he) hz' (hl.trans hu)).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num))
        (pow_le_pow_right₀ hq hh) (pow_nonneg (by linarith) _)
        (mul_nonneg (by norm_num) (scaledLoss_nonneg _ _ _))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one]

end Virial.RandomMatching.Overlap
