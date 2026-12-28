import Virial.RandomScalarVector
import Virial.RandomPoissonTransfer
import Virial.RandomSimpleCyclesParity

/-!
# Poisson comparison by insertion and reverse counting

The analytic terms are discharged by the scalar equation and successive
coordinate replacement. The remaining combinatorial input is an insertion
that changes just the intended count, an upper bound on reverse multiplicity,
and a bound on the lost mass. The identically zero indices are automatic.
-/

noncomputable section
open Finset
open scoped Classical

namespace Virial.RandomMatching.Stein.Scalar
open Smoothing Inventory

variable {n r m k : ℕ}

def pairWeight (_p : Pairing n r) : ℝ := 1 / (Fintype.card (Pairing n r) : ℝ)

theorem pairWeight_sum (f : Pairing n r → ℝ) :
    (∑ p, pairWeight p * f p) = pairAvg f := by
  unfold pairWeight pairAvg
  rw [← mul_sum, one_div, div_eq_mul_inv, mul_comm]

theorem pairWeight_total (n r : ℕ) : ∑ p : Pairing n r, pairWeight p = 1 := by
  simpa only [mul_one, pairAvg_const] using pairWeight_sum (fun _ : Pairing n r => 1)

/-- B and F are respectively total insertion and reverse weights at each pairing. -/
structure Flux (W : Pairing n r → Counts (Fin k)) (i : Fin k) (a : ℝ)
    (B F : Pairing n r → ℝ) : Prop where
  insert_le : ∀ p, B p ≤ a
  reverse_le : ∀ p, F p ≤ (W p i : ℝ)
  balance : ∀ f : Counts (Fin k) → ℝ,
    pairAvg (fun p => B p * f (birth (W p) i)) = pairAvg (fun p => F p * f (W p))

/-- A weighted table of successful insertions gives balance by swapping
the two finite sums. Multiplicities can be kept in each matrix entry. -/
theorem flux_of_matrix {W : Pairing n r → Counts (Fin k)} {i : Fin k} {a : ℝ}
    (T : Pairing n r → Pairing n r → ℝ)
    (hi : ∀ p, ∑ q, T p q ≤ a)
    (hr : ∀ q, ∑ p, T p q ≤ (W q i : ℝ))
    (ht : ∀ p q, T p q ≠ 0 → W q = birth (W p) i) :
    Flux W i a (fun p => ∑ q, T p q) (fun q => ∑ p, T p q) := by
  refine ⟨hi,hr,?_⟩
  intro f
  unfold pairAvg
  simp_rw [sum_mul]
  rw [sum_comm]
  refine congrArg (fun t : ℝ => t / (Fintype.card (Pairing n r) : ℝ)) ?_
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
  by_cases h : T p q = 0
  · simp [h]
  · rw [ht p q h]

def loss (W : Pairing n r → Counts (Fin k)) (i : Fin k) (a : ℝ)
    (B : Pairing n r → ℝ) : ℝ :=
  a + pairAvg (fun p => (W p i : ℝ)) - 2 * pairAvg B

private theorem put_here (x : Counts (Fin k)) (i : Fin k) :
    putAt x i (x i) = x := by
  funext j
  by_cases h : j = i <;> simp [putAt, h]

private theorem put_next (x : Counts (Fin k)) (i : Fin k) (t : ℕ) :
    putAt (birth x i) i t = putAt x i t := by
  funext j
  by_cases h : j = i <;> simp [birth, putAt, h]

theorem pairAvg_abs (f : Pairing n r → ℝ) :
    |pairAvg f| ≤ pairAvg (fun p => |f p|) := by
  unfold pairAvg
  rw [abs_div, abs_of_pos (pairCard_pos n r)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (pairCard_pos n r).le

theorem redraw_of_test {W : Pairing n r → Counts (Fin k)} {i : Fin k} {a D : ℝ}
    (ha : 1 ≤ a) (h : ∀ f : Counts (Fin k) → ℝ, (∀ x, |f x| ≤ 6 / Real.sqrt a) →
      |pairAvg (fun p => a * f (birth (W p) i) - (W p i : ℝ) * f (W p))| ≤ D) :
    Redraw pairWeight W i a D := by
  intro g hg
  let f (x : Counts (Fin k)) := solve a (fun j => g (putAt x i j)) (x i)
  have hb (x : Counts (Fin k)) : |f x| ≤ 6 / Real.sqrt a :=
    solve_bound (g := fun j => g (putAt x i j)) ha (fun _ => hg _) (x i)
  have he (x : Counts (Fin k)) :
      g x - avg (mass a) (fun j => g (putAt x i j)) =
        a * f (birth x i) - (x i : ℝ) * f x := by
    have hx : birth x i i = x i + 1 := by simp [birth, putAt]
    unfold f
    simp_rw [put_next, hx]
    rw [solve_eq (show 0 < a by linarith), put_here]
  rw [pairWeight_sum (fun p => g (W p)),
    pairWeight_sum (fun p => avg (mass a) (fun j => g (putAt (W p) i j))), ← pairAvg_sub]
  simp_rw [he]
  exact h f hb

theorem redraw_of_flux {W : Pairing n r → Counts (Fin k)} {i : Fin k} {a : ℝ}
    {B F : Pairing n r → ℝ} (ha : 1 ≤ a) (hf : Flux W i a B F) :
    Redraw pairWeight W i a ((6 / Real.sqrt a) * loss W i a B) := by
  apply redraw_of_test ha
  intro f hb
  let d (p : Pairing n r) :=
    (a - B p) * f (birth (W p) i) - ((W p i : ℝ) - F p) * f (W p)
  have hsplit (p : Pairing n r) :
      a * f (birth (W p) i) - (W p i : ℝ) * f (W p) =
        (B p * f (birth (W p) i) - F p * f (W p)) + d p := by
    unfold d
    ring
  have hmean : pairAvg B = pairAvg F := by
    simpa only [mul_one] using hf.balance (fun _ => 1)
  have hd (p : Pairing n r) : |d p| ≤
      (6 / Real.sqrt a) * ((a - B p) + ((W p i : ℝ) - F p)) := by
    have hi := sub_nonneg.mpr (hf.insert_le p)
    have hj := sub_nonneg.mpr (hf.reverse_le p)
    unfold d
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hi, abs_of_nonneg hj, mul_comm (6 / Real.sqrt a), add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hb _) hi) (mul_le_mul_of_nonneg_left (hb _) hj)
  simp_rw [hsplit]
  rw [pairAvg_add, pairAvg_sub, hf.balance f, sub_self, zero_add]
  refine (pairAvg_abs d).trans ((pairAvg_mono hd).trans_eq ?_)
  rw [pairAvg_mul, pairAvg_add, pairAvg_sub, pairAvg_sub, pairAvg_const, loss, hmean]
  ring

private theorem redraw_zero {W : Pairing n r → Counts (Fin k)} {i : Fin k} {D : ℝ}
    (hz : ∀ p, W p i = 0) (hd : 0 ≤ D) : Redraw pairWeight W i 0 D := by
  intro g _
  have h (p : Pairing n r) : avg (mass 0) (fun j => g (putAt (W p) i j)) = g (W p) := by
    have hp := put_here (W p) i
    rw [hz p] at hp
    unfold avg
    rw [tsum_eq_single 0]
    · simp [mass, hp]
    · intro b hb
      simp [mass, zero_pow hb]
  simp_rw [h]
  rwa [sub_self, abs_zero]

def active (i : ℕ) : Prop := i = 2 ∨ (4 ≤ i ∧ Even i)

theorem active_mean (hr : 3 ≤ r) {i : ℕ} (hi : active i) : 1 ≤ rawParameter r i := by
  have hr' : (2 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  rcases hi with h | h
  · subst i
    rw [rawParameter, if_pos rfl]
    nlinarith
  · have hh : i ≠ 2 := by omega
    have hp : 0 < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [rawParameter, if_neg hh, parameter, if_pos h, le_div_iff₀ hp, one_mul]
    have h₂ : (i : ℝ) ≤ 2^i := by exact_mod_cast (show i < 2^i from Nat.lt_two_pow_self).le
    exact h₂.trans (pow_le_pow_left₀ (by norm_num) hr' i)

theorem inactive_observed (i : Fin (m+1)) (hi : ¬ active i.val) (p : Pairing n r) :
    observed m p i = 0 := by
  change (circuits p i.val).card = 0
  by_contra h
  obtain ⟨s,hs⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨hc,hc'⟩ := mem_circuits.mp hs
  have he : Even i.val := hc ▸ hc'.even_card
  have hp := card_pos.mpr hc'.2.1
  apply hi
  by_cases hh : i.val = 2
  · exact Or.inl hh
  · refine Or.inr ⟨?_,he⟩
    obtain ⟨j,hj⟩ := he
    omega

theorem inactive_mean (r : ℕ) {i : ℕ} (hi : ¬ active i) : rawParameter r i = 0 := by
  unfold rawParameter parameter
  rw [if_neg (fun h => hi (Or.inl h)), if_neg (fun h => hi (Or.inr h))]

theorem rawBound_of_redraw (hr : 3 ≤ r) (D : Fin (m+1) → ℝ)
    (hd : ∀ i, ¬ active i.val → 0 ≤ D i)
    (hf : ∀ i : Fin (m+1), active i.val →
      Redraw pairWeight (@observed n r m) i (rawParameter r i.val) (D i)) :
    RawBound n r m (∑ i, D i) := by
  let a (i : Fin (m+1)) := rawParameter r i.val
  have hz (i : Fin (m+1)) (hi : ¬ active i.val) : a i = 0 := by
    exact inactive_mean r hi
  have ha (i : Fin (m+1)) : 0 ≤ a i := by
    by_cases h : active i.val
    · exact zero_le_one.trans (active_mean hr h)
    · exact (hz i h).ge
  have hc (i : Fin (m+1)) : Redraw pairWeight (@observed n r m) i (a i) (D i) := by
    by_cases h : active i.val
    · exact hf i h
    · rw [hz i h]
      exact redraw_zero (inactive_observed i h) (hd i h)
  intro P
  let g (v : Vector m) := if P v then (1 : ℝ) else 0
  have hg (v : Vector m) : |g v| ≤ 1 := by
    by_cases h : P v <;> simp [g,h]
  have h := telescope pairWeight (pairWeight_total n r) (m+1) (observed m) a D ha hc g hg
  rw [pairWeight_sum (fun p : Pairing n r => g (observed m p))] at h
  have he : pairAvg (fun p : Pairing n r => g (observed m p)) =
      pairingFraction n r (fun p => P (observed m p)) := by
    unfold pairAvg pairingFraction eventSet g
    rw [sum_boole]
  rw [he] at h
  simpa only [g, mul_ite, mul_one, mul_zero, rawPoisson, a] using h

/-- A finite comparison of the actual pairing inventory to all independent
Poisson coordinates. The free bounds D are summed over the whole prefix. -/
theorem rawBound_of_flux (hr : 3 ≤ r) (D : Fin (m+1) → ℝ) (hd : ∀ i, 0 ≤ D i)
    (hf : ∀ i : Fin (m+1), active i.val → ∃ B F : Pairing n r → ℝ,
      Flux (observed m) i (rawParameter r i.val) B F ∧
      (6 / Real.sqrt (rawParameter r i.val)) * loss (observed m) i (rawParameter r i.val) B ≤ D i) :
    RawBound n r m (∑ i, D i) := by
  apply rawBound_of_redraw hr D (fun i _ => hd i)
  intro i h
  obtain ⟨B,F,hf',hD⟩ := hf i h
  intro g hg
  exact (redraw_of_flux (active_mean hr h) hf' g hg).trans hD

end Virial.RandomMatching.Stein.Scalar
