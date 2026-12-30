import Virial.RandomConnectedReadings
import Virial.RandomConnectedReveal

/-!
# Finite adaptive searches from a prescribed partial matching

Every node can choose either side, a fresh stub and a set of marked
answers. Impossible transcripts carry zero mass. Hitting a mark uses
one unit of the required number of fresh hits.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}

namespace Search
variable {a : Prescription n r} {x : Stub n r} {d t k : ℕ}

def look (b : Bool) (p : Pairing n r) := if b then p.symm else p

def start (b : Bool) (e : Stub n r × Stub n r) := if b then e.2 else e.1

def known (b : Bool) (a : Prescription n r) : EdgeSet n r := (a.map (start b)).toFinset

def extend (b : Bool) (x y : Stub n r) (a : Prescription n r) :=
  (if b then (y,x) else (x,y)) :: a

theorem extend_fits (b : Bool) (x y : Stub n r) (a : Prescription n r) (p : Pairing n r) :
    Fits (extend b x y a) p ↔ look b p x = y ∧ Fits a p := by
  cases b <;> simp [Fits,extend,look,eq_comm]
  intro _
  rw [Equiv.eq_symm_apply,eq_comm]

theorem reads (b : Bool) (a : Prescription n r) (p q : Pairing n r)
    (h : ∀ y ∈ known b a, look b p y = look b q y) : present a p = present a q := by
  have he (e) (he : e ∈ a) : p e.1 = e.2 ↔ q e.1 = e.2 := by
    have hh := h (start b e) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩))
    cases b with
    | false => change p e.1 = q e.1 at hh; rw [hh]
    | true =>
      change p.symm e.2 = q.symm e.2 at hh
      rw [← Equiv.eq_symm_apply, ← Equiv.eq_symm_apply,hh]
  have ha : Fits a p ↔ Fits a q := ⟨fun hp e h' => (he e h').mp (hp e h'),
    fun hq e h' => (he e h').mpr (hq e h')⟩
  exact if_congr ha rfl rfl

def restricted (P : Law (Pairing n r)) (a : Prescription n r) (z : Pairing n r → ℝ) :=
  expectation P (fun p => present a p * z p)

theorem split_query (P : Law (Pairing n r)) (a : Prescription n r)
    (b : Bool) (x : Stub n r) (z : Pairing n r → ℝ) :
    restricted P a z = ∑ y, restricted P (extend b x y a) z := by
  unfold restricted expectation
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single (look b p x)]
  · simp [present,extend_fits]
  · intro y _ hy
    simp [present,extend_fits,Ne.symm hy]
  · simp

theorem split_mass (P : Law (Pairing n r)) (a : Prescription n r)
    (b : Bool) (x : Stub n r) :
    ∑ y, prob P (extend b x y a) = prob P a := by
  simpa only [restricted,mul_one] using (split_query P a b x (fun _ => 1)).symm

theorem next_hit (hP : Blocks P A) (hn : 0 < n) (hA : 0 ≤ A)
    {b : Bool} {W : EdgeSet n r} (hx : x ∉ known b a)
    (hs : A * (known b a).card ≤ (n:ℝ)) (hw : W.card ≤ k) :
    ∑ y ∈ W, prob P (extend b x y a) ≤ A * k / n * prob P a := by
  have he : ∑ y ∈ W, prob P (extend b x y a) =
      expectation P (fun p => if look b p x ∈ W then present a p else 0) := by
    change ∑ y ∈ W, expectation P (present (extend b x y a)) = _
    unfold expectation
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← mul_sum]
    dsimp only
    by_cases hx' : look b p x ∈ W
    · rw [if_pos hx',sum_eq_single_of_mem _ hx']
      · simp [present,extend_fits]
      · intro y _ hy
        simp [present,extend_fits,Ne.symm hy]
    · rw [if_neg hx',sum_eq_zero]
      intro y hy
      have hne : look b p x ≠ y := fun h => hx' (h ▸ hy)
      simp [present,extend_fits,hne]
  rw [he]
  have hpos (p : Pairing n r) : 0 ≤ present a p := by unfold present; split <;> norm_num
  cases b with
  | false =>
    exact adaptive_hit hP hn hA hx hs (present a) (fun _ => W) hpos
      (fun p q h => ⟨reads false a p q h,rfl⟩) (fun _ => hw)
  | true =>
    have hh := adaptive_hit (backwards_blocks hP) hn hA hx hs
      (fun p => present a p.symm) (fun _ => W) (fun _ => hpos _)
      (fun p q h => ⟨reads true a p.symm q.symm h,rfl⟩) (fun _ => hw)
    rw [backwards_avg,backwards_avg] at hh
    exact hh

/-- A bounded-depth decision tree proving an upper bound for a payoff.
Stop immediately on failure or after all required hits. The choice of
direction, slot, and marks is allowed to vary from node to node. -/
inductive Script (A : ℝ) (k : ℕ) (z : Pairing n r → ℝ) :
    Prescription n r → ℕ → ℕ → Prop where
  | stop {a d t} (h : ∀ p, Fits a p → z p ≤ if t = 0 then 1 else 0) :
      Script A k z a d t
  | ask {a d t} (b : Bool) (x : Stub n r) (W : EdgeSet n r)
      (hx : x ∉ known b a) (hs : A * (known b a).card ≤ (n:ℝ)) (hw : W.card ≤ k)
      (steps : ∀ y, Script A k z (extend b x y a) d (if y ∈ W then t else t+1)) :
      Script A k z a (d+1) (t+1)

theorem script_mass (hP : Blocks P A) (hn : 0 < n) (hA : 0 ≤ A)
    {z : Pairing n r → ℝ} (h : Script A k z a d t) :
    restricted P a z ≤ prob P a * ((d:ℝ) * (A*k/n))^t := by
  let ρ := A*k/n
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  induction h with
  | @stop a d t h =>
    change expectation P _ ≤ expectation P (present a) * _
    unfold expectation
    rw [sum_mul]
    refine sum_le_sum fun p _ => ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (P.nonneg p)
    by_cases hp : Fits a p
    · simp only [present, if_pos hp,one_mul]
      refine (h p hp).trans ?_
      by_cases ht : t = 0
      · simp [ht]
      · rw [if_neg ht]; positivity
    · simp [present,hp]
  | @ask a d t b x W hx hs hw _ ih =>
    let u := (d:ℝ)*ρ
    have hu : 0 ≤ u := by unfold u; positivity
    let p := fun y => prob P (extend b x y a)
    have hp (y) : 0 ≤ p y := Lift.nonneg _ _
    rw [split_query P a b x]
    refine (sum_le_sum fun y _ => ih y).trans ?_
    calc
      _ ≤ ∑ y, (p y * u^(t+1) + if y ∈ W then p y * u^t else 0) := by
        refine sum_le_sum fun y _ => ?_
        by_cases hy : y ∈ W
        · simp only [if_pos hy]
          exact le_add_of_nonneg_left (mul_nonneg (hp y) (by positivity))
        · simp only [if_neg hy,add_zero]
          rfl
      _ = prob P a * u^(t+1) + (∑ y ∈ W, p y) * u^t := by
        rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
          ← sum_mul,← sum_mul]
        unfold p
        rw [split_mass]
      _ ≤ prob P a * u^(t+1) + (ρ * prob P a) * u^t :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (next_hit hP hn hA hx hs hw) (by positivity))
      _ = prob P a * (u + ρ) * u^t := by rw [pow_succ]; ring
      _ ≤ prob P a * (u + ρ) * (u + ρ)^t :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu (le_add_of_nonneg_right hρ) _)
          (mul_nonneg (Lift.nonneg P a) (add_nonneg hu hρ))
      _ = _ := by
        rw [Nat.cast_add,Nat.cast_one,pow_succ]
        unfold u ρ
        ring

end Search

end Virial.RandomMatching.Connected
