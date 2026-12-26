import Virial.Crystals
import Virial.ShearBonds
import Virial.ShearFar
import Virial.ShearSymmetry

/-!
# The same infinite contact graphs at fifteen degrees

The vertex types, adjacency relations and block partition are unchanged
from the radial realizations. Only the period map and placement change.
-/

noncomputable section

namespace Virial.Crystal.Shear

open Virial.BlockGeometry

variable {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q : Color n → E} {J : E ≃ₗᵢ[ℝ] E}

private theorem same (J : E ≃ₗᵢ[ℝ] E) (x : period q) (b : Bool) (i j : Color n) :
    dist (place q J (x,b,i)) (place q J (x,b,j)) =
      dist (Crystal.place q (x,b,i)) (Crystal.place q (x,b,j)) := by
  simp only [dist_eq_norm, place, Crystal.place, raw, add_sub_add_left_eq_sub, a]

private theorem matched (hq : Gram q) (hJ : ∀ i, J (q i) = q (flip i))
    (x : period q) (i : Color n) :
    dist (place q J (x,false,i)) (place q J (x + delta q i,true,i)) = 1 := by
  have he : raw q (x + delta q i,true,i) - raw q (x,false,i) = q i := by
    change (x : E) + (q i - q (base n)) + q (base n) - ((x : E) + 0) = q i
    abel
  have h := generator_unit hq hJ _ _ _ he
  nlinarith only [h, dist_nonneg (x := place q J (x,false,i))
    (y := place q J (x + delta q i,true,i))]

theorem bond (hq : Gram q) (hJ : ∀ i, J (q i) = q (flip i))
    {u v : Site q} (h : (graph q).Adj u v) : dist (place q J u) (place q J v) = 1 := by
  rcases u with ⟨x, b, i⟩
  rcases v with ⟨y, c, j⟩
  change (x = y ∧ b = c ∧ i.1 ≠ j.1) ∨ (y,c,j) = (wiring q).mate (x,b,i) at h
  rcases h with ⟨rfl,rfl,hi⟩ | h
  · rw [same]
    exact bond_unit hq (Or.inl ⟨rfl, rfl, hi⟩)
  · rw [h]
    cases b
    · exact matched hq hJ x i
    · have h' := matched hq hJ (x - delta q i) i
      rw [sub_add_cancel] at h'
      rw [dist_comm]
      exact h'

private theorem opposite (hn : n = 3 ∨ n = 4) (hq : Gram q)
    (hJ : ∀ i, J (q i) = q (flip i)) (x y : period q) (i j : Color n)
    (h : ¬ (graph q).Adj (x,false,i) (y,true,j)) :
    3 ≤ dist (place q J (x,false,i)) (place q J (y,true,j)) ^ 2 := by
  by_cases hg : ∃ k, raw q (y,true,j) - raw q (x,false,i) = q k
  · obtain ⟨k,hk⟩ := hg
    rcases generator_sq hn hq hJ x y i j k hk with ⟨hi,hj,_⟩ | hl
    · subst i
      subst j
      have e : y = x + delta q k := by
        apply Subtype.ext
        change (y : E) = (x : E) + (q k - q (base n))
        change (y : E) + q (base n) - ((x : E) + 0) = q k at hk
        rw [← hk]
        abel
      subst y
      exact (h (Or.inr rfl)).elim
    · exact hl
  · exact far_unlike hn hq hJ x y i j hg

theorem across (hn : n = 3 ∨ n = 4) (hq : Gram q) (hJ : ∀ i, J (q i) = q (flip i))
    {u v : Site q} (ha : Apart q u v) (h : ¬ (graph q).Adj u v) :
    3 ≤ dist (place q J u) (place q J v) ^ 2 := by
  rcases u with ⟨x, b, i⟩
  rcases v with ⟨y, c, j⟩
  cases b <;> cases c
  · exact far_like hn hq J x y _ _ _ (ha.resolve_right (fun e => e rfl))
  · exact opposite hn hq hJ x y i j h
  · rw [dist_comm]
    exact opposite hn hq hJ y x j i (fun e => h e.symm)
  · exact far_like hn hq J x y _ _ _ (ha.resolve_right (fun e => e rfl))

theorem realize [FiniteDimensional ℝ E] (hn : n = 3 ∨ n = 4) (hq : Gram q)
    (hs : Submodule.span ℝ (Set.range q) = ⊤) (hp : Submodule.span ℝ (period q : Set E) = ⊤)
    (hJ : ∀ i, J (q i) = q (flip i)) :
    Realization (graph q) (place q J) (Apart q) (shifts q J) (n+1) (4*n) (optSq n) 3 := by
  have hne : delta q (true, 0) ≠ 0 := by
    intro h
    have e : q (true,0) - q (base n) = 0 := congrArg Subtype.val h
    have ef := hq.distinct (by omega) (sub_eq_zero.mp e)
    exact (show true ≠ false by decide) (congrArg Prod.fst ef)
  refine assemble (cell hn hq J hp) _ hne (connected q) (wiring q).bipartite
    (wiring q).regular (transitive hq hs hJ)
    (by rcases hn with rfl | rfl <;> norm_num [optSq])
    (bond hq hJ) ?_ (across hn hq hJ) ⟨?_,?_⟩
  · intro u v hne h
    by_cases ha : Apart q u v
    · have hle : optSq n ≤ 3 := by rcases hn with rfl | rfl <;> norm_num [optSq]
      exact hle.trans (across hn hq hJ ha h)
    rcases u with ⟨x,b,i⟩
    rcases v with ⟨y,c,j⟩
    have e : x = y ∧ b = c := by simpa [Apart] using ha
    rcases e with ⟨rfl,rfl⟩
    rw [same]
    exact lower hn hq hne h
  · obtain ⟨u,v,hu,hv,he⟩ := (exact_gaps hn hq).1
    have hlt : optSq n < 2 + Real.sqrt 2 := by
      have hle : optSq n ≤ 2 := by rcases hn with rfl | rfl <;> norm_num [optSq]
      linarith only [hle, two_bounds.1]
    have ha : ¬ Apart q u v := fun e => hlt.not_ge (he ▸ interblock hn hq e hv)
    rcases u with ⟨x,b,i⟩
    rcases v with ⟨y,c,j⟩
    have e : x = y ∧ b = c := by simpa [Apart] using ha
    rcases e with ⟨rfl,rfl⟩
    exact ⟨_,_,hu,hv,by rw [same, he]⟩
  · let k := base n
    have he := generator_exact hq hJ 0 0 k (by simp [raw,k])
    refine ⟨(0,false,k),(0,true,flip k), Or.inr (show false ≠ true by decide),?_,he⟩
    intro h
    rw [bond hq hJ h] at he
    norm_num at he

/-- Simultaneous realizations on one graph with two interblock minima. -/
theorem four :
    ∃ (q : Color 3 → EuclideanSpace ℝ (Fin 4))
      (J : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)),
      Gram q ∧ (∀ i, J (q i) = q (flip i)) ∧
      Realization (graph q) (Crystal.place q) (Apart q) (Crystal.shifts q) 4 12
        (3 / 2) (2 + Real.sqrt 2) ∧
      Realization (graph q) (place q J) (Apart q) (shifts q J) 4 12 (3 / 2) 3 := by
  obtain ⟨q,hq,hs,hp⟩ := frame_four
  obtain ⟨J,hJ⟩ := swap_exists hq hs
  rw [show (3 / 2 : ℝ) = optSq 3 by norm_num [optSq]]
  exact ⟨q,J,hq,hJ,radial (.inl rfl) hq hs hp, realize (.inl rfl) hq hs hp hJ⟩

theorem six :
    ∃ (q : Color 4 → EuclideanSpace ℝ (Fin 6))
      (J : EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6)),
      Gram q ∧ (∀ i, J (q i) = q (flip i)) ∧
      Realization (graph q) (Crystal.place q) (Apart q) (Crystal.shifts q) 5 16
        (4 / 3) (2 + Real.sqrt 2) ∧
      Realization (graph q) (place q J) (Apart q) (shifts q J) 5 16 (4 / 3) 3 := by
  obtain ⟨q,hq,hs,hp⟩ := frame_six
  obtain ⟨J,hJ⟩ := swap_exists hq hs
  rw [show (4 / 3 : ℝ) = optSq 4 by norm_num [optSq]]
  exact ⟨q,J,hq,hJ,radial (.inr rfl) hq hs hp, realize (.inr rfl) hq hs hp hJ⟩

end Virial.Crystal.Shear
