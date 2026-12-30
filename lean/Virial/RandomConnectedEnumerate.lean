import Virial.RandomConnectedPathPairs

/-!
# The full ordered sum, including the diagonal

Here the first script is free and the second shares its draws until
separation. Both scripts are summed over the full replacement tree.
All exceptional intersections are accounted for by the additive toll.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

open Residual
variable {n d u v : ℕ} {x y : Port n} {F : Prescription n 3}
    {B : Mask n d} {H : ℝ} {a b : Arm n}

theorem single_fee (hl : Legal F x y a b) {p : Pairing n 3}
    (ht : ∀ i, B.right (p i) = B.left i) (hp : Fits (F ++ path x y a b) p) :
    Residual.price B.left B.right F (path x y a b) =
      2^(a.length+b.length) * fee (draw B) x y a b := by
  have h := charged_sources B ∅ _ hl.sides (fit_right hp) hl.unique
  have hz : held B p ∅ = draw B := by
    funext i
    simp [held,clamp,pins]
  rw [hz,all_charges,sdiff_empty] at h
  rw [price_eq hp ht]
  have he : sources (path x y a b) \ sources F = sources (path x y a b) := by
    ext i
    rw [mem_sdiff]
    exact ⟨And.left,fun h' => ⟨h',disjoint_left.mp hl.fresh h'⟩⟩
  rw [he]
  exact h.symm

theorem single_le (B : Mask n d) (hl : Legal F x y a b) :
    Residual.price B.left B.right F (path x y a b) ≤
      2^(a.length+b.length) * fee (draw B) x y a b := by
  by_cases h : realizes B.left B.right (F ++ path x y a b)
  · obtain ⟨p,ht,hp⟩ := h
    exact (single_fee hl ht hp).le
  rw [Residual.price,dif_neg h]
  exact mul_nonneg (by positivity) (fee_nn _ _ _ _ _)

def twoWords (B : Mask n d) (F : Prescription n 3) (W : Finset (Bool × Fin n))
    (x y : Port n) (u v : ℕ) :=
  ∑ i ∈ family F W x y u v, ∑ j ∈ family F W x y u v,
    Residual.price B.left B.right F (code x y i ++ code x y j)

def oneWord (B : Mask n d) (F : Prescription n 3) (W : Finset (Bool × Fin n))
    (x y : Port n) (u v : ℕ) :=
  ∑ i ∈ family F W x y u v, Residual.price B.left B.right F (code x y i)

def delta (u v : ℕ) (H : ℝ) := toll u v (hazard u v H) H

def raw (T : X → Bool → X) (D : X → Law X) (x y : X)
    (u v : ℕ) (g : X → X → ℝ) :=
  ∑ a ∈ plans X u, ∑ b ∈ plans X v,
    wt T D x a * wt T D y b * g (finish T x a) (finish T y b) * replay T D x y a b g

theorem enumerate (hH : 0 ≤ H) (hu : ∀ r s, (draw B r).mass s ≤ H)
    (F : Prescription n 3) (W : Finset (Bool × Fin n)) (x y : Port n) (u v : ℕ) :
    twoWords B F W x y u v ≤
      ((2:ℝ)^(u+v))^2 * (raw turn (draw B) x y u v (close (draw B)) +
        join turn (draw B) x y u v (close (draw B)) * delta u v H) := by
  let D := draw B
  let L := (2:ℝ)^(u+v)
  let pay := fun i : Duo n => replay turn D x y i.1 i.2 (close D)
  have ht : 0 ≤ delta u v H := by unfold delta toll hazard; positivity
  have hp (i : Duo n) : 0 ≤ pay i :=
    follow_nn _ _ _ _ (fun z => follow_nn _ _ _ _ (fun t => (D z).nonneg t))
  let term := fun i : Duo n => (L * fee D x y i.1 i.2) * (L * (pay i + delta u v H))
  calc
    _ ≤ ∑ i ∈ family F W x y u v, term i := by
      refine sum_le_sum fun i hi => (sum_after_first hH hu hi).trans ?_
      have he := single_le B (mem_filter.mp hi).2.1
      obtain ⟨ha,hb⟩ := length_pair (mem_filter.mp hi).1
      rw [ha,hb] at he
      exact mul_le_mul_of_nonneg_right he
        (mul_nonneg (show 0 ≤ L by unfold L; positivity) (add_nonneg (hp i) ht))
    _ ≤ ∑ i ∈ scripts n u v, term i := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => ?_
      have hL : 0 ≤ L := by unfold L; positivity
      exact mul_nonneg (mul_nonneg hL (fee_nn _ _ _ _ _)) (mul_nonneg hL (add_nonneg (hp i) ht))
    _ = _ := by
      rw [← sum_fee,scripts,raw]
      simp only [sum_product,sum_mul,← sum_add_distrib,mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      simp only [term,pay,L,D,fee,close]
      ring

end Route
end Virial.RandomMatching.Connected
