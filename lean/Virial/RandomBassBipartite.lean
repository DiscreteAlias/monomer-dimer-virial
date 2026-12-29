import Virial.RandomBassPerron

/-! Equal multiplicities at opposite signs, including the trivial pair. -/
noncomputable section
open Matrix Finset SimpleGraph Polynomial
open scoped Classical
namespace Virial.RandomMatching.Inverse.Bass

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

def Signs (G : SimpleGraph V) :=
  ∃ s : V → ℝ, (∀ i, s i * s i = 1) ∧ ∀ i j, G.Adj i j → s i = -s j

variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Signs.charpoly (hs : Signs G) : (-(G.adjMatrix ℝ)).charpoly = (G.adjMatrix ℝ).charpoly := by
  obtain ⟨s,h₁,h₂⟩ := hs
  have hD : diagonal s * diagonal s = 1 := by
    rw [diagonal_mul_diagonal]
    simp [h₁]
  have he : diagonal s * G.adjMatrix ℝ * diagonal s = -(G.adjMatrix ℝ) := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.neg_apply,SimpleGraph.adjMatrix_apply]
    by_cases ha : G.Adj i j
    · rw [if_pos ha,h₂ i j ha,mul_one,neg_mul,h₁]
    · simp [ha]
  rw [← he, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,hD,Matrix.one_mul]

def count (a : V → ℝ) (t : ℝ) : ℕ := ∑ i, if a i = t then 1 else 0

theorem count_map (a : V → ℝ) (t : ℝ) :
    (univ.val.map a).count t = count a t := by
  have h (s : Multiset ℝ) :
      s.count t = (s.map (fun x => if x = t then 1 else 0 : ℝ → ℕ)).sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons b s ih =>
      by_cases he : b = t
      · subst b; simp [ih, Nat.add_comm]
      · simp [he, Ne.symm he,ih]
  rw [h, Multiset.map_map]
  rfl

variable (h : (G.adjMatrix ℝ).IsHermitian)

theorem root_count (t : ℝ) :
    (G.adjMatrix ℝ).charpoly.roots.count t = count h.eigenvalues t := by
  rw [h.roots_charpoly_eq_eigenvalues]
  exact count_map _ _

theorem count_neg (hs : Signs G) (t : ℝ) :
    count h.eigenvalues (-t) = count h.eigenvalues t := by
  let f := fun i => -h.eigenvalues i
  have he : (-(G.adjMatrix ℝ)).charpoly = ∏ i, (X - C (f i)) := by
    have ha : -(G.adjMatrix ℝ) = Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary (diagonal f) := by
      conv_lhs => rw [h.spectral_theorem]
      rw [← map_neg]
      congr 1
      ext i j
      by_cases hx : i = j <;> simp [Matrix.diagonal_apply,f,hx]
    rw [ha,Unitary.conjStarAlgAut_apply,Matrix.charpoly_mul_comm,← Matrix.mul_assoc]
    simp [Matrix.charpoly_diagonal]
  rw [hs.charpoly] at he
  have hr : (G.adjMatrix ℝ).charpoly.roots = univ.val.map f := by
    rw [he,Polynomial.roots_prod]
    · simp
    · simp [prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]
  rw [← root_count h t,hr,count_map]
  simp [count,f,neg_eq_iff_eq_neg]

theorem count_top (hr : G.IsRegularOfDegree d) (hc : G.Connected) :
    count h.eigenvalues d = 1 := by
  letI : Nonempty V := hc.nonempty
  obtain ⟨i,hi⟩ := ev_exists h hr
  rw [count,sum_eq_single i]
  · rw [if_pos hi]
  · intro j _ hn
    exact if_neg fun hj => hn (ev_unique h hr hc hj hi)
  · simp

theorem count_extreme (hr : G.IsRegularOfDegree d) (hc : G.Connected) (hs : Signs G)
    (hd : 0 < d) :
    (univ.filter fun i => |h.eigenvalues i| = (d:ℝ)).card = 2 := by
  have he : (univ.filter fun i => |h.eigenvalues i| = (d:ℝ)).card =
      count h.eigenvalues d + count h.eigenvalues (-d) := by
    have hh (s : Finset V) : s.card = ∑ _i ∈ s, (1:ℕ) := by simp
    rw [hh, sum_filter, count,count,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hp : 0 < (d:ℝ) := by exact_mod_cast hd
    rcases le_total 0 (h.eigenvalues i) with hu|hu
    · rw [abs_of_nonneg hu,if_neg (show h.eigenvalues i ≠ -(d:ℝ) by linarith),add_zero]
    · rw [abs_of_nonpos hu,if_neg (show h.eigenvalues i ≠ (d:ℝ) by linarith),zero_add]
      simp [neg_eq_iff_eq_neg]
  rw [he, count_neg h hs,count_top h hr hc]

end Virial.RandomMatching.Inverse.Bass
