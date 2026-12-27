import Virial.RandomLoop

/-!
# One-row averaging

For a choice of one stub per row, give that stub score 1-r and the
others score 1. The mean of the product over a subset is its row weight.
This expresses the loop series as a sum over two full choices.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Loop

variable {n r : ℕ}

def score (f : Fin n → Fin r) (a : Fin n × Fin r) : ℝ :=
  if f a.1 = a.2 then 1 - (r : ℝ) else 1

private def localScore (s : Finset (Fin n × Fin r)) (i : Fin n) (j : Fin r) : ℝ :=
  1 - if (i,j) ∈ s then (r : ℝ) else 0

private theorem prod_score_row (s : Finset (Fin n × Fin r)) (f : Fin n → Fin r) (i : Fin n) :
    (∏ a ∈ s.filter (fun a => a.1 = i), score f a) = localScore s i (f i) := by
  have ho (a : Fin n × Fin r) (ha : a ∈ s.filter (fun a => a.1 = i))
      (hne : a ≠ (i, f i)) : score f a = 1 := by
    have hi := (mem_filter.mp ha).2
    apply if_neg
    intro he
    exact hne (Prod.ext hi (by change a.2 = f i; rw [← hi, he]))
  by_cases h : (i, f i) ∈ s
  · have hmem : (i, f i) ∈ s.filter (fun a => a.1 = i) := mem_filter.mpr ⟨h, rfl⟩
    rw [prod_eq_single_of_mem (f := score f) (i, f i) hmem ho]
    simp [score, localScore, h]
  · rw [prod_eq_one (fun a ha => ho a ha (by
      intro he
      exact h (he ▸ (mem_filter.mp ha).1)))]
    simp [localScore, h]

private theorem sum_localScore (s : Finset (Fin n × Fin r)) (i : Fin n) :
    (∑ j : Fin r, localScore s i j) =
      (r : ℝ) * (1 - ((s.filter (fun a => a.1 = i)).card : ℝ)) := by
  have hc : (univ.filter (fun j => (i,j) ∈ s)).card = (s.filter (fun a => a.1 = i)).card := by
    refine card_bij (fun j _ => (i,j)) ?_ ?_ ?_
    · exact fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).2, rfl⟩
    · exact fun _ _ _ _ he => congrArg Prod.snd he
    · rintro ⟨x,j⟩ ha
      obtain ⟨hs, he⟩ := mem_filter.mp ha
      change x = i at he
      subst x
      exact ⟨j, mem_filter.mpr ⟨mem_univ _, hs⟩, rfl⟩
  unfold localScore
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, hc, card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul]
  ring

theorem sum_prod_score (s : Finset (Fin n × Fin r)) :
    (∑ f : Fin n → Fin r, ∏ a ∈ s, score f a) = (r : ℝ)^n * rowWt s := by
  calc
    _ = ∑ f : Fin n → Fin r, ∏ i, localScore s i (f i) := by
      refine sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_fiberwise s Prod.fst (score f)]
      exact prod_congr rfl fun i _ => prod_score_row s f i
    _ = ∏ i, ∑ j, localScore s i j :=
      (Fintype.prod_sum (κ := fun _ : Fin n => Fin r) (localScore s)).symm
    _ = _ := by
      simp only [sum_localScore, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, rowWt]

def edgeScore (p : Pairing n r) (f g : Fin n → Fin r) (a : Fin n × Fin r) : ℝ :=
  score f a * score g (p a)

theorem sum_prod_edgeScore (p : Pairing n r) (s : Finset (Fin n × Fin r)) :
    (∑ f : Fin n → Fin r, ∑ g : Fin n → Fin r, ∏ a ∈ s, edgeScore p f g a) =
      ((r : ℝ)^n * (r : ℝ)^n) * (rowWt s * rowWt (s.map p.toEmbedding)) := by
  have hg : (∑ g : Fin n → Fin r, ∏ a ∈ s, score g (p a)) =
      (r : ℝ)^n * rowWt (s.map p.toEmbedding) := by
    have h := sum_prod_score (s.map p.toEmbedding)
    simp only [prod_map] at h
    exact h
  simp only [edgeScore, prod_mul_distrib, ← mul_sum, ← sum_mul]
  rw [sum_prod_score, hg]
  ring

def gram (p : Pairing n r) (f g : Fin n → Fin r) : PowerSeries ℝ :=
  ∏ a, (1 + PowerSeries.C (edgeScore p f g a) * PowerSeries.X)

private theorem product_coeff {α : Type} [Fintype α] [DecidableEq α] (v : α → ℝ) (k : ℕ) :
    PowerSeries.coeff k (∏ a, (1 + PowerSeries.C (v a) * PowerSeries.X)) =
      ∑ s ∈ (univ : Finset α).powersetCard k, ∏ a ∈ s, v a := by
  have he : ((univ : Finset α).powerset.filter (fun s => k = s.card)) =
      (univ : Finset α).powersetCard k := by
    ext s
    simp [eq_comm]
  rw [prod_one_add (f := fun a => PowerSeries.C (v a) * PowerSeries.X), map_sum,
    ← he, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_mul_distrib, prod_const, ← map_prod, PowerSeries.coeff_C_mul_X_pow]

theorem sum_gram (p : Pairing n r) :
    (∑ f : Fin n → Fin r, ∑ g : Fin n → Fin r, gram p f g) =
      PowerSeries.C ((r : ℝ)^n * (r : ℝ)^n) * PowerSeries.mk (loopCoeff p) := by
  apply PowerSeries.ext
  intro k
  simp only [map_sum, gram, product_coeff, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  calc
    _ = ∑ f : Fin n → Fin r, ∑ s ∈ (univ : Finset (Fin n × Fin r)).powersetCard k,
          ∑ g : Fin n → Fin r, ∏ a ∈ s, edgeScore p f g a :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ s ∈ (univ : Finset (Fin n × Fin r)).powersetCard k,
          ∑ f : Fin n → Fin r, ∑ g : Fin n → Fin r, ∏ a ∈ s, edgeScore p f g a := sum_comm
    _ = _ := by
      rw [loopCoeff, mul_sum]
      exact sum_congr rfl fun s _ => sum_prod_edgeScore p s

end Virial.RandomMatching.Loop
