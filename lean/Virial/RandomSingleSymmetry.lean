import Virial.RandomSingleLocal

/-!
# The image bound from symmetry within right stub types

For an unconditioned lift each type contains all sheets over one edge.
Exchanging the right endpoints inside a type preserves the law. The
argument also applies before conditioning on simplicity in the noisy model.
-/
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse
open Estimation

variable {n r k : ℕ} {A : ℝ} {P : Law (Pairing n r)}

abbrev Stub (n r : ℕ) := Fin n × Fin r

def hit (s t : Finset (Stub n r)) (x y : Stub n r) : Set (Pairing n r) :=
  {p | s.image p = t ∧ p x = y}

def RightSymmetry (P : Law (Pairing n r)) (A : ℝ) :=
  ∀ y : Stub n r, ∃ B : Finset (Stub n r), 2*(n:ℝ) ≤ A * B.card ∧
    ∀ z ∈ B, ∀ p, P.mass (p.trans (Equiv.swap y z)) = P.mass p

theorem hit_swap (s t : Finset (Stub n r)) (x y z : Stub n r)
    (hy : y ∉ t) (hz : z ∉ t) (he : ∀ p, P.mass (p.trans (Equiv.swap y z)) = P.mass p) :
    eventMass P (hit s t x y) = eventMass P (hit s t x z) := by
  let w := Equiv.swap y z
  let e : Equiv.Perm (Pairing n r) :=
    ⟨fun p => p.trans w, fun p => p.trans w.symm,
      by intro p; apply Equiv.ext; intro a; simp, by intro p; apply Equiv.ext; intro a; simp⟩
  have ht : t.image w = t := by
    have hh : t.image w = t.image id := by
      refine image_congr fun u hu => ?_
      exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction) (by rintro rfl; contradiction)
    simpa using hh
  have hiff (p : Pairing n r) : e p ∈ hit s t x z ↔ p ∈ hit s t x y := by
    have him : s.image (e p) = (s.image p).image w := by rw [image_image]; rfl
    have h₁ : s.image (e p) = t ↔ s.image p = t := by
      rw [him]
      constructor
      · intro hu
        exact (Finset.image_injective w.injective) (hu.trans ht.symm)
      · intro hu
        rw [hu,ht]
    have h₂ : e p x = z ↔ p x = y := by
      change w (p x) = z ↔ _
      calc
        _ ↔ w (p x) = w y := by simp [w]
        _ ↔ _ := w.injective.eq_iff
    exact and_congr h₁ h₂
  rw [eventMass, eventMass, tsum_fintype, tsum_fintype,
    ← Equiv.sum_comp e ((hit s t x z).indicator P.mass)]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p ∈ hit s t x y
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hiff p).mpr h)]
    exact (he p).symm
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hiff p).mp h)]


theorem hit_sum (P : Law (Pairing n r)) (s t : Finset (Stub n r)) (x : Stub n r)
    (B : Finset (Stub n r)) :
    ∑ z ∈ B, eventMass P (hit s t x z) =
    eventMass P {p | s.image p = t ∧ p x ∈ B} := by
  simp only [eventMass,tsum_fintype]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : s.image p = t <;> simp [hit, Set.indicator, h, sum_ite_eq]

theorem hit_bound (hp : RightSymmetry P A) (hn : 0 < n) (hA : 0 ≤ A)
    {s t : Finset (Stub n r)} {x y : Stub n r} (hy : y ∉ t) (ht : A * t.card ≤ (n:ℝ)) :
    eventMass P (hit s t x y) ≤ (A/n) * eventMass P {p | s.image p = t} := by
  obtain ⟨B,hB,hperm⟩ := hp y
  have hc : (n:ℝ) ≤ A * (B \ t).card := by
    have hc' : (B.card : ℝ) ≤ (B \ t).card + (t.card:ℝ) := by
      exact_mod_cast (show B.card ≤ (B \ t).card + t.card by
        have hu : B ⊆ (B \ t) ∪ t := by intro z hz; simp; tauto
        exact (card_le_card hu).trans (card_union_le _ _))
    linarith [mul_le_mul_of_nonneg_left hc' hA]
  have hu : ((B \ t).card:ℝ) * eventMass P (hit s t x y) ≤
      eventMass P {p | s.image p = t} := by
    have he (z) (hz : z ∈ B \ t) : eventMass P (hit s t x z) = eventMass P (hit s t x y) :=
      (hit_swap s t x y z hy (mem_sdiff.mp hz).2 (hperm z (mem_sdiff.mp hz).1)).symm
    have he' := hit_sum P s t x (B \ t)
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul] at he'
    rw [he']
    exact eventMass_mono _ (fun p h => h.1)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ)), mul_comm]
  refine (mul_le_mul_of_nonneg_right hc (event_nonneg _ _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hu hA

theorem RightSymmetry.image_bound (hp : RightSymmetry P A) (hn : 0 < n)
    (hA : 0 ≤ A) (hk : A * k ≤ (n:ℝ)) : ImageBound P A k := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro t _ _
    rw [card_empty, Nat.factorial_zero, Nat.cast_one, pow_zero, one_mul]
    refine hasSum_le ?_ (eventMass_hasSum _ _) P.total
    intro p
    by_cases h : p ∈ {u : Pairing n r | (∅ : Finset (Stub n r)).image u = t}
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      exact P.nonneg _
  | @insert x s hx ih =>
    intro t he hs
    have ht : t.card = s.card + 1 := by rw [← he, card_insert_of_notMem hx]
    have hs' : s.card ≤ k := by rw [card_insert_of_notMem hx] at hs; omega
    let E := fun y => hit s (t.erase y) x y
    have hu : eventMass P {p | (insert x s).image p = t} ≤
        ∑ y ∈ t, eventMass P (E y) := by
      simp only [eventMass, tsum_fintype]
      rw [sum_comm]
      refine sum_le_sum fun p _ => ?_
      have nn (y : Stub n r) : 0 ≤ (E y).indicator P.mass p :=
        Set.indicator_nonneg (fun _ _ => P.nonneg _) _
      by_cases h : (insert x s).image p = t
      · have hy : p x ∈ t := h ▸ mem_image_of_mem p (mem_insert_self x s)
        have hh : p ∈ E (p x) := by
          refine ⟨?_,rfl⟩
          rw [← h, ← image_erase p.injective, erase_insert hx]
        rw [Set.indicator_of_mem (show p ∈ {u : Pairing n r | (insert x s).image u = t} from h)]
        have hsu := single_le_sum (fun y (_ : y ∈ t) => nn y) hy
        rw [Set.indicator_of_mem hh] at hsu
        exact hsu
      · rw [Set.indicator_of_notMem (show p ∉ {u : Pairing n r | (insert x s).image u = t} from h)]
        exact sum_nonneg fun y _ => nn y
    refine hu.trans ?_
    have hl (y) (hy : y ∈ t) : eventMass P (E y) ≤
        (A/n) * (s.card.factorial * (A/n)^s.card) := by
      have hc : (t.erase y).card = s.card := by rw [card_erase_of_mem hy, ht]; omega
      have ht' : A * ((t.erase y).card:ℝ) ≤ (n:ℝ) := by
        rw [hc]
        exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs') hA).trans hk
      refine (hit_bound hp hn hA (notMem_erase _ _) ht').trans ?_
      exact mul_le_mul_of_nonneg_left (ih _ hc.symm hs') (by positivity)
    refine (sum_le_sum hl).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, ht, card_insert_of_notMem hx, Nat.factorial_succ,
      Nat.cast_mul, pow_succ]
    ring

end Virial.RandomMatching.Inverse
