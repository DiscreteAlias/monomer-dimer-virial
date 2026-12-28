import Virial.RandomVirialPoisson

/-!
# Couplings on labelled bipartite graphs

Summing a joint table over all stub pairings with a given adjacency
matrix gives a coupling of that matrix with a Poisson vector. Every
graph event has its uniform labelled probability. Joint events retain
the lower bounds proved on the matching part of the pairing table.
-/

noncomputable section
open Finset
open scoped Classical

namespace Virial.RandomMatching.Inventory

variable {n r m : ℕ}

abbrev GraphTable (n m : ℕ) := Adj n → Vector m → ℝ

def graphTable (J : Table n r m) : GraphTable n m :=
  fun A v => ∑ p, if pairGraph p = A then J p v else 0

def graphEvent (T : GraphTable n m) (P : Adj n → Vector m → Prop) : ℝ :=
  ∑' v, ∑ A, if P A v then T A v else 0

structure GraphMarginals (r : ℕ) (T : GraphTable n m) : Prop where
  nonneg : ∀ A v, 0 ≤ T A v
  rows : ∀ P : Adj n → Prop,
    HasSum (fun v => ∑ A, if P A then T A v else 0) (fraction n r P)
  cols : ∀ v, ∑ A, T A v = poisson r m v

theorem GraphMarginals.graph {T : GraphTable n m} (hT : GraphMarginals r T)
    (P : Adj n → Prop) : graphEvent T (fun A _ => P A) = fraction n r P :=
  (hT.rows P).tsum_eq

theorem GraphMarginals.row {T : GraphTable n m} (hT : GraphMarginals r T)
    (A : Adj n) : HasSum (T A) (fraction n r (fun B => B = A)) := by
  convert hT.rows (fun B => B = A) using 1
  funext v
  rw [sum_eq_single A]
  · simp
  · intro B _ hB
    exact if_neg hB
  · simp

theorem GraphMarginals.vector {T : GraphTable n m} (hT : GraphMarginals r T)
    (P : Vector m → Prop) :
    graphEvent T (fun _ v => P v) = ∑' v, if P v then poisson r m v else 0 := by
  unfold graphEvent
  refine tsum_congr fun v => ?_
  by_cases hv : P v <;> simp [hv,hT.cols]

theorem graphTable_nonneg {J : Table n r m} (hJ : Marginals J) (A : Adj n) (v : Vector m) :
    0 ≤ graphTable J A v := by
  refine sum_nonneg fun p _ => ?_
  split
  · exact hJ.nonneg p v
  · exact le_rfl

theorem graphTable_sum (J : Table n r m) (P : Adj n → Prop) (v : Vector m) :
    (∑ A, if P A then graphTable J A v else 0) =
      ∑ p, if P (pairGraph p) then J p v else 0 := by
  calc
    _ = ∑ A, ∑ p, if pairGraph p = A then
        (if P (pairGraph p) then J p v else 0) else 0 := by
      refine sum_congr rfl fun A _ => ?_
      rw [graphTable]
      by_cases h : P A
      · rw [if_pos h]
        refine sum_congr rfl fun p _ => ?_
        by_cases he : pairGraph p = A <;> simp [he,h]
      · rw [if_neg h]
        symm
        refine sum_eq_zero fun p _ => ?_
        by_cases he : pairGraph p = A <;> simp [he,h]
    _ = _ := by rw [sum_comm]; simp

theorem graphTable_cols {J : Table n r m} (hJ : Marginals J) (v : Vector m) :
    ∑ A, graphTable J A v = poisson r m v := by
  simpa only [if_true,hJ.cols] using graphTable_sum J (fun _ => True) v

theorem graphTable_rows (hn : r ≤ n) {J : Table n r m} (hJ : Marginals J)
    (P : Adj n → Prop) :
    HasSum (fun v => ∑ A, if P A then graphTable J A v else 0) (fraction n r P) := by
  let f (p : Pairing n r) (v : Vector m) := if P (pairGraph p) then J p v else 0
  let b (p : Pairing n r) := if P (pairGraph p) then simpleMass p else 0
  have h (p : Pairing n r) : HasSum (f p) (b p) := by
    by_cases hp : P (pairGraph p)
    · simpa only [f,b,if_pos hp] using hJ.rows p
    · simp [f,b,hp]
  have he : ∑ p, b p = fraction n r P :=
    (simpleMass_event (fun p : Pairing n r => P (pairGraph p))).trans
      (pairing_conditional hn P)
  rw [← he]
  simp_rw [graphTable_sum J P]
  exact hasSum_sum (f := f) (a := b) (s := univ) fun p _ => h p

theorem graphTable_marginals (hn : r ≤ n) {J : Table n r m} (hJ : Marginals J) :
    GraphMarginals r (graphTable J) :=
  ⟨graphTable_nonneg hJ,graphTable_rows hn hJ,graphTable_cols hJ⟩

theorem graphEvent_eq {J : Table n r m} (hJ : Marginals J)
    (P : Adj n → Vector m → Prop) :
    graphEvent (graphTable J) P =
      ∑ p, ∑' v, if P (pairGraph p) v then J p v else 0 := by
  let f (p : Pairing n r) (v : Vector m) := if P (pairGraph p) v then J p v else 0
  have hs (p : Pairing n r) : Summable (f p) := by
    refine Summable.of_nonneg_of_le ?_ ?_ (hJ.rows p).summable
    · intro v
      unfold f
      split
      · exact hJ.nonneg p v
      · exact le_rfl
    · intro v
      unfold f
      split
      · exact le_rfl
      · exact hJ.nonneg p v
  have ht := hasSum_sum (f := f) (a := fun p => ∑' v, f p v) (s := univ)
    (fun p _ => (hs p).hasSum)
  refine Eq.trans ?_ ht.tsum_eq
  exact tsum_congr fun v => graphTable_sum J (fun A => P A v) v

/-- The target event only needs to hold on the simple pairing support and
only when the Poisson vector agrees with the observed count vector. -/
theorem onMatch_graph_lower {J : Table n r m} (hJ : Marginals J)
    (Q : Pairing n r → Vector m → Prop) (P : Adj n → Vector m → Prop)
    (h : ∀ p, SimplePair p → Q p (observed m p) → P (pairGraph p) (observed m p)) :
    onMatch J Q ≤ graphEvent (graphTable J) P := by
  rw [graphEvent_eq hJ, onMatch]
  refine sum_le_sum fun p _ => ?_
  let f (v : Vector m) := if P (pairGraph p) v then J p v else 0
  have hf (v : Vector m) : 0 ≤ f v := by
    unfold f
    split
    · exact hJ.nonneg p v
    · exact le_rfl
  have hs : Summable f := by
    refine Summable.of_nonneg_of_le hf ?_ (hJ.rows p).summable
    intro v
    unfold f
    split
    · exact le_rfl
    · exact hJ.nonneg p v
  have hv := le_hasSum hs.hasSum (observed m p) (fun v _ => hf v)
  refine le_trans ?_ hv
  by_cases hq : Q p (observed m p)
  · rw [if_pos hq]
    by_cases hp : SimplePair p
    · unfold f
      exact le_of_eq (if_pos (h p hp hq)).symm
    · have hz := le_hasSum (hJ.rows p) (observed m p) (fun v _ => hJ.nonneg p v)
      rw [simpleMass,if_neg hp] at hz
      exact hz.trans (hf _)
  · rw [if_neg hq]
    exact hf _

end Virial.RandomMatching.Inventory
