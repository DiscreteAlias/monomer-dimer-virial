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

theorem root_lt (hq : 1 < q) (z : ℂ) (hz : z ∈ M.roots) : ‖z‖ < q^2 := by
  rw [roots,mem_insert,mem_union] at hz
  rcases hz with rfl|h|h
  · rw [norm_one]; nlinarith
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rw [fst,norm_pow]
    exact pow_lt_pow_left₀ ((pair q (M.eig i)).smaller hq (M.strict i hi)) (norm_nonneg _) (by decide)
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rw [snd,norm_pow]
    exact pow_lt_pow_left₀ ((pair q (M.eig i)).swap.smaller hq (M.strict i hi)) (norm_nonneg _) (by decide)

def moment (m : ℕ) := ∑ z ∈ M.roots, (M.mult z:ℂ)*z^m

theorem point_sum {a : ℂ} (ha : a ∈ M.roots) (k m : ℕ) :
    (∑ z ∈ M.roots, ((if z = a then k else 0 : ℕ) : ℂ)*z^m) = k*a^m := by
  rw [sum_eq_single a]
  · simp
  · intro z _ hz; rw [if_neg hz,Nat.cast_zero,zero_mul]
  · exact fun h => (h ha).elim

theorem moment_eq (m : ℕ) : M.moment m = M.extra +
    ∑ i ∈ M.inside, (powerSum q (M.eig i) (2*m):ℂ) := by
  unfold moment mult
  simp only [Nat.cast_add,Nat.cast_sum,add_mul,sum_mul]
  rw [sum_add_distrib,M.point_sum (mem_insert_self _ _) M.extra m,one_pow,mul_one,sum_comm]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [sum_add_distrib, M.point_sum (M.mem_fst hi),M.point_sum (M.mem_snd hi),
    Nat.cast_one,one_mul,one_mul,(pair q (M.eig i)).even]
  rfl

def relative (a : ℝ) (n : ℕ) := ∑ z ∈ M.roots, (M.mult z:ℂ) *
  (((a:ℂ)^2*z)/(q:ℂ)^2)^(n+1)

theorem relative_zero (hq : 1 < q) {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) :
    Tendsto (M.relative a) atTop (𝓝 0) := by
  unfold relative
  have h (z : ℂ) (hz : z ∈ M.roots) : Tendsto
      (fun n : ℕ => (M.mult z:ℂ)*(((a:ℂ)^2*z)/(q:ℂ)^2)^(n+1)) atTop (𝓝 0) := by
    have ht : ‖(a:ℂ)^2 * z / (q:ℂ)^2‖ < 1 := by
      rw [norm_div,norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_pos (by linarith : 0 < q),
        div_lt_one (by nlinarith : 0 < q^2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ha hu)).trans_lt (M.root_lt hq z hz)
    have he := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht).comp (tendsto_add_atTop_nat 1)
    simpa only [mul_zero,Function.comp_def] using he.const_mul (M.mult z:ℂ)
  simpa using tendsto_finset_sum M.roots h

end Modes

end Virial.RandomMatching.Inverse.Bass
