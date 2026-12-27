import Virial.RootLaw
import Virial.DensityLimit
import Virial.Actions

/-!
# A quantitative bound on monomers in a transitive bipartite graph

Truncate the path-tree recursion with terminal value one. Deleting a vertex
increases the vacancy on the opposite color and decreases it on the same
color. At the root this compares depth k+1 with depth k. Both depths tend
to the physical vacancy by the resolvent column estimate.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace Virial.Spectral

variable {X : Type*} [DecidableEq X] {G : SimpleGraph X} [G.LocallyFinite]
  {t : ℝ} {r : X} {n : ℕ} {A : TreeSpace X →L[ℂ] TreeSpace X} {μ : Measure ℝ}

namespace Truncation

/-- The prohibited set includes the current tip. -/
def step (G : SimpleGraph X) [G.LocallyFinite] (t : ℝ) : ℕ → Finset X → X → ℝ
  | 0, _, _ => 1
  | k+1, s, x => (1 + t * ∑ y ∈ G.neighborFinset x,
      if y ∈ s then 0 else step G t k (insert y s) y)⁻¹

theorem bounds (ht : 0 < t) (k : ℕ) (s : Finset X) (x : X) :
    0 < step G t k s x ∧ step G t k s x ≤ 1 := by
  induction k generalizing s x with
  | zero => simp [step]
  | succ k ih =>
    have hs : 0 ≤ ∑ y ∈ G.neighborFinset x,
        if y ∈ s then 0 else step G t k (insert y s) y :=
      Finset.sum_nonneg fun y _ => by split <;> [exact le_rfl; exact (ih _ _).1.le]
    have h := mul_nonneg ht.le hs
    rw [step]
    exact ⟨inv_pos.mpr (by linarith only [h]), inv_le_one_of_one_le₀ (by linarith only [h])⟩

/-- Compare the recursive denominators in opposite directions on the two colors. -/
theorem delete (ht : 0 < t) (c : G.Coloring (Fin 2)) (u : X)
    (k : ℕ) (s : Finset X) (x : X) :
    (c x = c u → step G t k (insert u s) x ≤ step G t k s x) ∧
    (c x ≠ c u → step G t k s x ≤ step G t k (insert u s) x) := by
  induction k generalizing s x with
  | zero => simp [step]
  | succ k ih =>
    let F (v : Finset X) (y : X) := if y ∈ v then 0 else step G t k (insert y v) y
    have hp (v : Finset X) : 0 < 1 + t * ∑ y ∈ G.neighborFinset x, F v y := by
      have h : 0 ≤ ∑ y ∈ G.neighborFinset x, F v y := by
        apply Finset.sum_nonneg
        intro y _
        dsimp only [F]
        split
        · exact le_rfl
        · exact (bounds (G := G) ht _ _ _).1.le
      positivity
    rw [step, step]
    constructor
    · intro hx
      apply (inv_le_inv₀ (hp (insert u s)) (hp s)).mpr
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) ht.le)
      intro y hy
      have hyu : c y ≠ c u := by
        rw [← hx]
        exact c.valid ((G.mem_neighborFinset x y).mp hy).symm
      have hy' : y ≠ u := fun e => hyu (congrArg c e)
      change F s y ≤ F (insert u s) y
      dsimp only [F]
      by_cases h : y ∈ s
      · simp [h]
      rw [if_neg h, if_neg (by simp [h, hy']), Finset.insert_comm y u]
      exact (ih (insert y s) y).2 hyu
    · intro hx
      apply (inv_le_inv₀ (hp s) (hp (insert u s))).mpr
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) ht.le)
      intro y hy
      have he : c x ≠ c y := c.valid ((G.mem_neighborFinset x y).mp hy)
      have hyu : c y = c u := by omega
      change F (insert u s) y ≤ F s y
      dsimp only [F]
      by_cases h : y ∈ s
      · simp [h]
      rw [if_neg h]
      split
      · exact (bounds (G := G) ht _ _ _).1.le
      · rw [Finset.insert_comm]
        exact (ih (insert y s) y).1 hyu

theorem symmetry (e : G ≃g G) (k : ℕ) (s : Finset X) (x : X) :
    step G t k (s.image e) (e x) = step G t k s x := by
  induction k generalizing s x with
  | zero => rfl
  | succ k ih =>
    rw [step, step]
    apply congrArg (fun a : ℝ => (1 + t * a)⁻¹)
    symm
    refine Finset.sum_bij (fun y _ => e y) ?_ ?_ ?_ ?_
    · exact fun y hy => (G.mem_neighborFinset _ _).mpr
        (e.map_adj_iff.mpr ((G.mem_neighborFinset _ _).mp hy))
    · exact fun _ _ _ _ he => e.injective he
    · intro y hy
      obtain ⟨u, rfl⟩ := e.surjective y
      exact ⟨u, (G.mem_neighborFinset _ _).mpr
        (e.map_adj_iff.mp ((G.mem_neighborFinset _ _).mp hy)), rfl⟩
    · intro y _
      have hm : e y ∈ s.image e ↔ y ∈ s := by
        constructor
        · intro h
          obtain ⟨z, hz, he⟩ := Finset.mem_image.mp h
          exact e.injective he ▸ hz
        · exact Finset.mem_image_of_mem e
      simp only [hm, ← Finset.image_insert, ih]

theorem message (ht : 0 < t) (r : X) (m : ℕ) :
    ∃ R, Message (children G r) t R m ∧ R [] = step G t (m+1) {r} r := by
  classical
  let R := fun l : List X => if Valid G r l then
    step G t (m + 1 - l.length) (seen r l) (tip r l) else 1
  refine ⟨R, ⟨?_, ?_⟩, by simp [R, Valid, tip, seen]⟩
  · intro l
    dsimp only [R]
    split
    · exact bounds ht _ _ _
    · exact ⟨one_pos, le_rfl⟩
  · intro l hl
    by_cases hv : Valid G r l
    · have he : m + 1 - l.length = (m - l.length) + 1 := by omega
      have hs : (∑ x ∈ children G r l, R (x :: l)) =
          ∑ x ∈ G.neighborFinset (tip r l), if x ∈ seen r l then 0
            else step G t (m - l.length) (insert x (seen r l)) x := by
        rw [children, if_pos hv, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x hx
        by_cases h : x ∈ seen r l
        · simp [h]
        have hc : Valid G r (x :: l) := by
          rw [Valid]
          exact ⟨hv, (G.mem_neighborFinset _ _).mp hx, h⟩
        have hi : seen r (x :: l) = insert x (seen r l) := by
          rw [seen, seen, List.toFinset_cons, Finset.insert_comm]
        simp [R, hc, h, hi, tip]
      rw [hs]
      dsimp only [R]
      rw [if_pos hv, he, step]
    · simp [R, children, hv]

theorem limit (law : RootLaw G r n A μ) (hd : G.IsRegularOfDegree (n+1)) (ht : 0 < t) :
    Tendsto (fun k => step G t (k+1) {r} r) atTop (𝓝 (1 - rho μ (4 * n) t)) := by
  obtain ⟨a, f, hw, hf⟩ := column_exists law.selfAdjoint law.adjacency ht
  have he := law.density ht
  unfold g at he
  have hf' : f [] = ((1 - rho μ (4 * n) t : ℝ) : ℂ) := by
    rw [hf, Complex.ofReal_sub, Complex.ofReal_one, ← he, sub_sub_cancel]
  have hb (l : List X) : (children G r l).card ≤ n+1 := by
    cases l with
    | nil => rw [children_root, SimpleGraph.card_neighborFinset_eq_degree, hd.degree_eq]
    | cons x l => exact (children_le hd r x l).trans (Nat.le_succ _)
  have hz : Tendsto (fun k : ℕ => rate t (n+1) ^ k * energy t (n+1) f) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (rate_bounds ht (n+1)).1
      (rate_bounds ht (n+1)).2).mul_const (energy t (n+1) f)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hz.eventually (gt_mem_nhds (show 0 < ε ^ 2 by positivity))] with k hk
  obtain ⟨R, hR, hr⟩ := message (G := G) ht r k
  have hh := (hw.root_bound ht hb hR).trans_lt hk
  rw [hf', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hr] at hh
  rw [dist_comm, Real.dist_eq]
  exact lt_of_not_ge fun h => hh.not_ge (pow_le_pow_left₀ hε.le h 2)

end Truncation

open Truncation

/-- In particular the spectral measure cannot lose a positive fraction of
vertices at zero. No choice of a perfect matching on a quotient is needed. -/
theorem RootLaw.vacancy_bound (law : RootLaw G r n A μ) (hd : G.IsRegularOfDegree (n+1))
    (hb : G.IsBipartite) (hs : ∀ y : X, ∃ e : G ≃g G, e r = y) (ht : 0 < t) :
    t * (↑n + 1 : ℝ) * (1 - rho μ (4 * n) t) ^ 2 ≤ rho μ (4 * n) t := by
  obtain ⟨c⟩ := hb
  let v := fun k => step G t (k+1) {r} r
  have h (k : ℕ) : v (k+1) * (1 + t * ((↑n + 1 : ℝ) * v k)) ≤ 1 := by
    let F (y : X) := if y ∈ ({r} : Finset X) then (0 : ℝ)
      else step G t (k+1) (insert y {r}) y
    have hle : (↑n + 1 : ℝ) * v k ≤ ∑ y ∈ G.neighborFinset r, F y := by
      calc
        _ = ∑ _y ∈ G.neighborFinset r, v k := by
          rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree,
            hd.degree_eq, Nat.cast_add, Nat.cast_one]
        _ ≤ _ := by
          refine Finset.sum_le_sum fun y hy => ?_
          have ha := (G.mem_neighborFinset _ _).mp hy
          obtain ⟨e, he⟩ := hs y
          have hv := symmetry (t := t) e (k+1) {r} r
          rw [Finset.image_singleton, he] at hv
          dsimp only [F, v]
          rw [if_neg (by simpa using ha.ne'), Finset.pair_comm y r, ← hv]
          exact (delete ht c r (k+1) {y} y).2 (c.valid ha.symm)
    have hp := (bounds (G := G) ht (k+1+1) {r} r).1
    apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hle ht.le)) hp.le).trans
    have hpos : 0 < 1 + t * ∑ y ∈ G.neighborFinset r, F y :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht.le
        ((mul_nonneg (by positivity) (bounds (G := G) ht (k+1) {r} r).1.le).trans hle))
    rw [step]
    exact le_of_eq (inv_mul_cancel₀ hpos.ne')
  have hl : Tendsto v atTop (𝓝 (1 - rho μ (4 * n) t)) := Truncation.limit law hd ht
  have hlim := (hl.comp (tendsto_add_atTop_nat 1)).mul
    (((hl.const_mul ((n : ℝ) + 1)).const_mul t).const_add 1)
  have hh := le_of_tendsto hlim (Eventually.of_forall h)
  linarith only [hh]

end Virial.Spectral
