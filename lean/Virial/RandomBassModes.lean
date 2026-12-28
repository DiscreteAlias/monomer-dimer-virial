import Virial.RandomBassRoots

/-! The finite spectral catalogue of all nontrivial squared roots, including
the extra unit roots and both copies at a repeated quadratic root. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Bass
open Estimation
variable {V : Type} {q : ℝ}

structure Modes (V : Type) (q : ℝ) where
  eig : V → ℝ
  inside : Finset V
  extra : ℕ
  strict : ∀ i ∈ inside, |eig i| < q+1

namespace Modes
variable (M : Modes V q)

def fst (i : V) := (pair q (M.eig i)).x^2
def snd (i : V) := (pair q (M.eig i)).y^2
def roots := insert 1 (M.inside.image M.fst ∪ M.inside.image M.snd)
def label (u : ℝ) : ℕ := ∑ i ∈ M.inside, if M.eig i ^ 2 = u then 1 else 0
def mult (z : ℂ) : ℕ := (if z = 1 then M.extra else 0) +
  ∑ i ∈ M.inside, ((if z = M.fst i then 1 else 0) + (if z = M.snd i then 1 else 0))

theorem mem_fst {i} (hi : i ∈ M.inside) : M.fst i ∈ M.roots :=
  mem_insert_of_mem (mem_union_left _ (mem_image_of_mem M.fst hi))

theorem mem_snd {i} (hi : i ∈ M.inside) : M.snd i ∈ M.roots :=
  mem_insert_of_mem (mem_union_right _ (mem_image_of_mem M.snd hi))

theorem supported (z : ℂ) (hz : z ∉ M.roots) : M.mult z = 0 := by
  have he : z ≠ 1 := fun h => hz (h.symm ▸ mem_insert_self _ _)
  rw [mult,if_neg he,zero_add]
  refine sum_eq_zero fun i hi => ?_
  rw [if_neg (show z ≠ M.fst i from fun h => hz (h.symm ▸ M.mem_fst hi)),
    if_neg (show z ≠ M.snd i from fun h => hz (h.symm ▸ M.mem_snd hi)), add_zero]

theorem ihara (hq : 1 < q) (u : ℝ) (z : ℂ) (hl : q ≤ ‖z‖)
    (he : (z+q)^2 = (u:ℂ)*z) :
    M.mult z = if z^2 = (q:ℂ)^2 then 2*M.label u else M.label u := by
  have hn : z ≠ 1 := by intro h; rw [h,norm_one] at hl; exact hq.not_ge hl
  rw [mult,if_neg hn,zero_add,label]
  simp only [fst,snd,Pair.hits _ hq hl he]
  split
  · rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split <;> norm_num
  · rfl

end Modes
end Virial.RandomMatching.Inverse.Bass
