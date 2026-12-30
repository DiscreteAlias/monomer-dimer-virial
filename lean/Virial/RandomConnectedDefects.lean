import Virial.RandomConnectedReveal

/-!
# Exponential cost of repeated rows in a two-sided exposure

Forwards and backwards queries need not be independent. The sum of
the two row deficits counts an internal queried pair twice, which only
increases the exponential bound.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}

variable {k : ℕ} {x : Stub n r} {s t : EdgeSet n r}

def usedRows (s : EdgeSet n r) := s.image Prod.fst

def forbidden (s t : EdgeSet n r) (p : Pairing n r) : EdgeSet n r :=
  (usedRows (s.image p) ∪ usedRows t) ×ˢ univ

def deficit (s t : EdgeSet n r) (p : Pairing n r) :=
  s.card - (usedRows (s.image p) \ usedRows t).card

def tilt (s t : EdgeSet n r) (p : Pairing n r) : ℝ := 16 ^ deficit s t p

theorem forbidden_card (hs : s.card ≤ k) (ht : t.card ≤ k) (p : Pairing n r) :
    (forbidden s t p).card ≤ (k+k)*r := by
  rw [forbidden, card_product, card_univ, Fintype.card_fin]
  refine Nat.mul_le_mul_right _ ((card_union_le _ _).trans ?_)
  exact Nat.add_le_add (card_image_le.trans (card_image_le.trans hs)) (card_image_le.trans ht)

theorem deficit_insert (hx : x ∉ s) (t : EdgeSet n r) (p : Pairing n r) :
    deficit (insert x s) t p =
      deficit s t p + if p x ∈ forbidden s t p then 1 else 0 := by
  let R := usedRows (s.image p)
  let T := usedRows t
  have hr : (R \ T).card ≤ s.card :=
    (card_le_card sdiff_subset).trans (card_image_le.trans card_image_le)
  have he : usedRows ((insert x s).image p) = insert (p x).1 R := by
    simp only [usedRows, R, image_insert]
  have hm : p x ∈ forbidden s t p ↔ (p x).1 ∈ R ∨ (p x).1 ∈ T := by
    simp only [forbidden,mem_product,mem_union,mem_univ,and_true,R,T]
  unfold deficit
  rw [card_insert_of_notMem hx,he,if_congr hm rfl rfl]
  change s.card + 1 - (insert (p x).1 R \ T).card = s.card - (R \ T).card + _
  by_cases h : (p x).1 ∈ R ∨ (p x).1 ∈ T
  · have hu : insert (p x).1 R \ T = R \ T := by
      ext y
      simp only [mem_sdiff, mem_insert]
      rcases h with hh|hh <;> by_cases hy : y = (p x).1 <;> simp_all
    rw [hu,if_pos h]
    omega
  · have hu : insert (p x).1 R \ T = insert (p x).1 (R \ T) := by
      ext y
      simp only [mem_sdiff,mem_insert]
      by_cases hy : y = (p x).1 <;> simp_all
    have hn : (p x).1 ∉ R \ T := fun he' => h (Or.inl (mem_sdiff.mp he').1)
    rw [hu,card_insert_of_notMem hn,if_neg h]
    omega

def hitRate (n r k : ℕ) (A : ℝ) := A * (((k+k)*r:ℕ):ℝ) / n

theorem tilt_step (hP : Blocks P A) (hn : 0 < n) (hA : 0 ≤ A)
    (hk : A * k ≤ (n:ℝ)) (hs : s.card ≤ k) (ht : t.card ≤ k) (hx : x ∉ s) :
    expectation P (tilt (insert x s) t) ≤
      (1 + 15 * hitRate n r k A) * expectation P (tilt s t) := by
  let g := fun p : Pairing n r => if p x ∈ forbidden s t p then tilt s t p else 0
  have he : expectation P g ≤ hitRate n r k A * expectation P (tilt s t) := by
    refine adaptive_hit hP hn hA hx
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) hA).trans hk)
      (tilt s t) (forbidden s t) (fun p => by unfold tilt; positivity) ?_ (forbidden_card hs ht)
    intro p q hp
    simp only [tilt,deficit,forbidden,image_congr hp,and_self]
  have hstep (p : Pairing n r) : tilt (insert x s) t p = tilt s t p + 15 * g p := by
    unfold g tilt
    rw [deficit_insert hx, pow_add]
    split <;> norm_num <;> ring
  have hid : expectation P (tilt (insert x s) t) =
      expectation P (tilt s t) + 15 * expectation P g := by
    simp only [expectation,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun p _ => by rw [hstep]; ring
  rw [hid]
  linarith

theorem tilt_bound (hP : Blocks P A) (hn : 0 < n) (hA : 0 ≤ A)
    (hk : A * k ≤ (n:ℝ)) (hsmall : 30 * k * hitRate n r k A ≤ 1)
    (hs : s.card ≤ k) (ht : t.card ≤ k) :
    expectation P (tilt s t) ≤ 1 + 30 * s.card * hitRate n r k A := by
  have hf : 0 ≤ hitRate n r k A := by unfold hitRate; positivity
  induction s using Finset.induction_on with
  | empty => simp [expectation,tilt,deficit,Lift.total]
  | @insert x s hx ih =>
    rw [card_insert_of_notMem hx] at hs
    have hu : s.card ≤ k := by omega
    have hb := ih hu
    have htwo : expectation P (tilt s t) ≤ 2 := by
      have hm := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu : (s.card:ℝ) ≤ k) hf
      linarith
    refine (tilt_step hP hn hA hk hu ht hx).trans ?_
    rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_left htwo hf]

def defects (s t : EdgeSet n r) (p : Pairing n r) :=
  deficit s t p + deficit t s p.symm

def defectCharge (s t : EdgeSet n r) (p : Pairing n r) : ℝ :=
  if defects s t p = 0 then 0 else 4 ^ defects s t p

private theorem combine_pow (a b : ℕ) :
    (if a+b = 0 then (0:ℝ) else 4^(a+b)) ≤ 16^a + 16^b - 2 := by
  have h (j : ℕ) : ((4:ℝ)^j) ^ 2 = 16^j := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  split
  · next he => norm_num [show a = 0 by omega, show b = 0 by omega]
  · next he =>
    rw [pow_add,← h a,← h b]
    have hg : (4:ℝ) ≤ 4^a * 4^b := by
      rw [← pow_add]
      simpa using (pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num) (show 1 ≤ a+b by omega))
    nlinarith only [sq_nonneg ((4:ℝ)^a - 4^b),hg]

theorem defect_bound (hP : Blocks P A) (hn : 0 < n) (hA : 0 ≤ A)
    (hk : A * k ≤ (n:ℝ)) (hsmall : 30 * k * hitRate n r k A ≤ 1)
    (hs : s.card ≤ k) (ht : t.card ≤ k) :
    expectation P (defectCharge s t) ≤ 60 * k * hitRate n r k A := by
  have h1 := tilt_bound hP hn hA hk hsmall hs ht
  have h2 := tilt_bound (backwards_blocks hP) hn hA hk hsmall ht hs
  rw [backwards_avg] at h2
  have hf : 0 ≤ hitRate n r k A := by unfold hitRate; positivity
  have h3 : expectation P (defectCharge s t) ≤
      expectation P (tilt s t) + expectation P (fun p => tilt t s p.symm) - 2 := by
    have hc : (2:ℝ) = ∑ p, P.mass p * 2 := by rw [← sum_mul,Lift.total,one_mul]
    unfold expectation
    conv_rhs => rw [hc,← sum_add_distrib,← sum_sub_distrib]
    refine sum_le_sum fun p _ => ?_
    rw [← mul_add,← mul_sub]
    exact mul_le_mul_of_nonneg_left (combine_pow _ _) (P.nonneg p)
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs : (s.card:ℝ) ≤ k) hf,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht : (t.card:ℝ) ≤ k) hf]

end Virial.RandomMatching.Connected
