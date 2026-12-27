import Virial.RandomOccup
import Virial.RandomLogTransfer

/-! Exact first moments of occupancy counts by uniformity on a subset orbit. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching

variable {n r e : ℕ}

theorem pairAvg_image (s : Finset (Fin n × Fin r)) (hs : s.card = e)
    (f : Finset (Fin n × Fin r) → ℝ) :
    pairAvg (fun p : Pairing n r => f (s.image p)) =
      (∑ t ∈ univ.powersetCard e, f t) / ((n*r).choose e : ℝ) := by
  let D := (univ : Finset (Fin n × Fin r)).powersetCard e
  have hD (t : Finset (Fin n × Fin r)) : t ∈ D ↔ t.card = e :=
    by simp [D]
  have hc : D.card = (n*r).choose e := by simp [D, card_powersetCard]
  have hd : (0:ℝ) < D.card := Nat.cast_pos.mpr (card_pos.mpr ⟨s,(hD s).mpr hs⟩)
  have hx (t) (ht : t ∈ D) :
      pairAvg (fun p : Pairing n r => f (t.image p)) =
      pairAvg (fun p : Pairing n r => f (s.image p)) := by
    have he := hs.trans ((hD t).mp ht).symm
    obtain ⟨g, hg, _⟩ := orbit_equiv s s t t he he (by rwa [inter_self,inter_self])
    let E : Equiv.Perm (Pairing n r) :=
      ⟨fun p => g.trans p, fun p => g.symm.trans p, by intro p; apply Equiv.ext; intro x; simp, by intro p; apply Equiv.ext; intro x; simp⟩
    unfold pairAvg
    congr 1
    rw [← hg]
    simp only [image_image]
    exact Equiv.sum_comp E (fun p => f (s.image p))
  have hy (p : Pairing n r) : ∑ t ∈ D, f (t.image p) = ∑ t ∈ D, f t := by
    refine sum_bij' (fun t _ => t.image p) (fun t _ => t.image p.symm) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      rwa [hD, card_image_of_injective _ p.injective, ← hD]
    · intro t ht
      rwa [hD, card_image_of_injective _ p.symm.injective, ← hD]
    · intro t _
      simp [image_image, Function.comp_def]
    · intro t _
      simp [image_image, Function.comp_def]
    · intros; rfl
  rw [← hc, eq_div_iff hd.ne', mul_comm, ← nsmul_eq_mul, ← sum_const]
  calc
    _ = ∑ t ∈ D, pairAvg (fun p : Pairing n r => f (t.image p)) :=
      sum_congr rfl fun t ht => (hx t ht).symm
    _ = _ := by
      rw [← pairAvg_sum D (fun t (p : Pairing n r) => f (t.image p))]
      simp only [hy, pairAvg_const]
      rfl

theorem pairAvg_filter_card (P : Finset (Fin n × Fin r) → Prop) [DecidablePred P]
    (F : Finset (Finset (Fin n × Fin r))) (h : ∀ s, s ∈ F ↔ s.card = e ∧ P s) :
    pairAvg (fun p : Pairing n r => ((F.filter fun s => P (s.image p)).card : ℝ)) =
      (F.card:ℝ)^2 / ((n*r).choose e : ℝ) := by
  have hf : ((univ : Finset (Fin n × Fin r)).powersetCard e).filter P = F := by
    ext s
    simp [h]
  let f (t : Finset (Fin n × Fin r)) : ℝ := if P t then 1 else 0
  have hx (p : Pairing n r) :
      ((F.filter fun s => P (s.image p)).card : ℝ) = ∑ s ∈ F, f (s.image p) := by
    simp [f]
  simp only [hx]
  rw [pairAvg_sum F (fun s (p : Pairing n r) => f (s.image p))]
  calc
    _ = ∑ _s ∈ F, (F.card:ℝ) / ((n*r).choose e : ℝ) := by
      refine sum_congr rfl fun s hs => ?_
      rw [pairAvg_image s ((h s).mp hs).1]
      simp [f, hf]
    _ = _ := by rw [sum_const, nsmul_eq_mul, sq, mul_div_assoc]

theorem pairAvg_eligiblePairs (n r e : ℕ) :
    pairAvg (fun p : Pairing n r => ((eligiblePairs p e).card : ℝ)) =
      ((eligibleSets n r e).card:ℝ)^2 / ((n*r).choose e : ℝ) :=
  pairAvg_filter_card Eligible _ (fun _ => mem_eligibleSets)

theorem pairAvg_doublePairs (n r e : ℕ) :
    pairAvg (fun p : Pairing n r => ((doublePairs p e).card : ℝ)) =
      ((doubleSets n r e).card:ℝ)^2 / ((n*r).choose e : ℝ) :=
  pairAvg_filter_card DoubleRows _ (fun _ => mem_doubleSets)

theorem pairAvg_exceptionalPairs (n r e : ℕ) :
    pairAvg (fun p : Pairing n r => ((exceptionalPairs p e).card : ℝ)) =
      ((eligibleSets n r e).card:ℝ)^2 / ((n*r).choose e : ℝ) -
      ((doubleSets n r e).card:ℝ)^2 / ((n*r).choose e : ℝ) := by
  rw [← pairAvg_eligiblePairs, ← pairAvg_doublePairs, ← pairAvg_sub]
  refine congrArg pairAvg (funext fun p => ?_)
  rw [exceptionalPairs, card_sdiff_of_subset (doublePairs_subset p e),
    Nat.cast_sub (card_le_card (doublePairs_subset p e))]

end Virial.RandomMatching
