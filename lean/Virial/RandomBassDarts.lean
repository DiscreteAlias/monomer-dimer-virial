import Virial.RandomBassTrace
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-! Realize the trace identity on the directed edges of a finite simple graph. -/
noncomputable section
open Matrix Finset SimpleGraph
open scoped Classical

namespace Virial.RandomMatching.Inverse.Bass
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

def origin : Matrix G.Dart V ℝ := Matrix.of fun e i => if e.fst = i then 1 else 0
def target : Matrix G.Dart V ℝ := Matrix.of fun e i => if e.snd = i then 1 else 0
def reverse : Matrix G.Dart G.Dart ℝ := Matrix.of fun e f => if e.symm = f then 1 else 0
def nonbacktracking : Matrix G.Dart G.Dart ℝ :=
  Matrix.of fun e f => if e.snd = f.fst ∧ e.symm ≠ f then 1 else 0

theorem reverse_mul {W : Type} (C : Matrix G.Dart W ℝ) (i : G.Dart) (j : W) :
    (reverse G * C) i j = C i.symm j := by
  rw [Matrix.mul_apply, sum_eq_single i.symm]
  · simp [reverse]
  · intro e _ he
    simp [reverse, Ne.symm he]
  · simp

theorem source_count (v : V) :
    (univ.filter fun e : G.Dart => e.fst = v).card = G.degree v := by
  rw [← G.card_neighborSet_eq_degree v, ← card_univ]
  refine card_bij' (fun e h => (⟨e.snd, by exact (mem_filter.mp h).2 ▸ e.adj⟩ : G.neighborSet v))
    (fun u _ => (⟨(v,u.val),u.property⟩ : G.Dart)) ?_ ?_ ?_ ?_
  · intros; exact mem_univ _
  · intros; exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  · intro e h
    apply Dart.ext
    exact Prod.ext (mem_filter.mp h).2.symm rfl
  · intros; rfl

theorem dart_card (hr : G.IsRegularOfDegree d) :
    Fintype.card G.Dart = Fintype.card V * d := by
  have e : G.Dart ≃ Σ v : V, G.neighborSet v :=
    ⟨fun u => ⟨u.fst,u.snd,u.adj⟩,fun v => ⟨(v.1,v.2.val),v.2.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  simp [Fintype.card_congr e, Fintype.card_sigma, G.card_neighborSet_eq_degree, hr.degree_eq]

theorem adjacency : (origin G)ᵀ * target G = G.adjMatrix ℝ := by
  ext i j
  rw [Matrix.mul_apply, SimpleGraph.adjMatrix_apply]
  by_cases h : G.Adj i j
  · let a : G.Dart := ⟨(i,j),h⟩
    rw [if_pos h, sum_eq_single a]
    · simp [origin,target,a]
    · intro e _ he
      by_cases hi : e.fst = i
      · have hj : e.snd ≠ j := fun hj => he (Dart.ext (Prod.ext hi hj))
        simp [target,hj]
      · simp [origin,hi]
    · simp
  · rw [if_neg h]
    refine sum_eq_zero fun e _ => ?_
    by_cases hi : e.fst = i
    · have hj : e.snd ≠ j := fun hj => h (hi ▸ hj ▸ e.adj)
      simp [target,hj]
    · simp [origin,hi]

theorem origin_sq (hr : G.IsRegularOfDegree d) :
    (origin G)ᵀ * origin G = ((d:ℝ)-1+1) • (1 : Matrix V V ℝ) := by
  ext i j
  rw [Matrix.mul_apply, sub_add_cancel, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simp only [origin,Matrix.transpose_apply,Matrix.of_apply,ite_mul,one_mul,zero_mul,
      ite_self,if_true,if_pos rfl, smul_eq_mul, mul_one]
    simp [← Finset.sum_filter, source_count, hr.degree_eq]
  · rw [if_neg h,smul_zero]
    refine sum_eq_zero fun e _ => ?_
    by_cases hi : e.fst = i
    · simp [origin,hi,h]
    · simp [origin,hi]

def incidence (hr : G.IsRegularOfDegree d) : Incidence V G.Dart ((d:ℝ)-1) where
  X := origin G
  Y := target G
  J := reverse G
  flip := by ext i j; rw [reverse_mul]; rfl
  back := by ext i j; rw [reverse_mul]; rfl
  square := by
    ext i j
    rw [reverse_mul, Matrix.one_apply]
    simp [reverse]
  regular := origin_sq G hr

theorem matrix_eq (hr : G.IsRegularOfDegree d) : (incidence G hr).B = nonbacktracking G := by
  ext i j
  change (target G * (origin G)ᵀ - reverse G) i j = _
  rw [Matrix.sub_apply, Matrix.mul_apply, sum_eq_single i.snd]
  · by_cases h : i.symm = j
    · subst j; simp [target,origin,reverse,nonbacktracking]
    · simp [target,origin,reverse,nonbacktracking,h,eq_comm,Ne.symm h]
  · intro v _ hv
    simp [target,Ne.symm hv]
  · simp

theorem hermitian : (G.adjMatrix ℝ).IsHermitian := by
  change (G.adjMatrix ℝ)ᴴ = G.adjMatrix ℝ
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, G.transpose_adjMatrix]

theorem trace_formula (hr : G.IsRegularOfDegree d) (m : ℕ) :
    ((nonbacktracking G)^(2*m)).trace = Fintype.card G.Dart - 2*(Fintype.card V:ℝ) +
      ∑ i, powerSum ((d:ℝ)-1) ((hermitian G).eigenvalues i) (2*m) := by
  have e : (incidence G hr).A = G.adjMatrix ℝ := adjacency G
  have hh : (incidence G hr).A.IsHermitian := e.symm ▸ hermitian G
  have he := (incidence G hr).even_trace hh m
  have aux : hh.eigenvalues = (hermitian G).eigenvalues := by
    generalize (incidence G hr).A = A at hh e ⊢
    subst A
    rfl
  rw [matrix_eq,aux] at he
  exact he

theorem trace_nonneg (m : ℕ) : 0 ≤ ((nonbacktracking G)^m).trace := by
  have hn (k : ℕ) (e f : G.Dart) : 0 ≤ ((nonbacktracking G)^k) e f := by
    induction k generalizing e f with
    | zero => rw [pow_zero, Matrix.one_apply]; split <;> norm_num
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      refine sum_nonneg fun g _ => mul_nonneg (ih _ _) ?_
      simp only [nonbacktracking, Matrix.of_apply]
      split <;> norm_num
  exact sum_nonneg fun e _ => hn m e e

end Virial.RandomMatching.Inverse.Bass
