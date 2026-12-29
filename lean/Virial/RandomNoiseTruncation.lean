import Virial.RandomNoiseOverlap

/-! Certified finite approximations to the limiting error sum. Split each
product into a prefix and an independent tail. The tail contributes a
multiplicative lower bound using its squared root-mean differences. -/
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation

variable {X : Type*} {m t : ℕ}

theorem overlap_hasSum (p q : Law X) :
    HasSum (fun x => min (p.mass x) (q.mass x)) (overlap p q) := by
  rw [← overlap_opt]
  exact overlap_sum p q

theorem affinity_overlap (p q : Law X) :
    (1 - overlap p q)^2 ≤ 1 - affinity p q ^ 2 := by
  let a := 2 - overlap p q
  let b := affinity p q
  have ha : 0 < a := by
    unfold a
    linarith [(overlap_affinity p q).trans (affinity_le_one p q)]
  have h (x : X) : 2*a*b * jointRoot p q x ≤
      a^2 * min (p.mass x) (q.mass x) +
        b^2 * (p.mass x + q.mass x - min (p.mass x) (q.mass x)) := by
    have hx := Real.sq_sqrt (p.nonneg x)
    have hy := Real.sq_sqrt (q.nonneg x)
    unfold jointRoot
    rcases le_total (p.mass x) (q.mass x) with he|he
    · rw [min_eq_left he,add_sub_cancel_left]
      nlinarith only [sq_nonneg (a * Real.sqrt (p.mass x) - b * Real.sqrt (q.mass x)),
        congrArg (fun z => a^2*z) hx,congrArg (fun z => b^2*z) hy]
    · rw [min_eq_right he,add_sub_cancel_right]
      nlinarith only [sq_nonneg (a * Real.sqrt (q.mass x) - b * Real.sqrt (p.mass x)),
        congrArg (fun z => a^2*z) hy,congrArg (fun z => b^2*z) hx]
  have H := overlap_hasSum p q
  have hs := hasSum_le h ((affinity_hasSum p q).mul_left (2*a*b))
    ((H.mul_left (a^2)).add (((p.total.add q.total).sub H).mul_left (b^2)))
  have hx : b^2 ≤ a * overlap p q := by
    apply le_of_mul_le_mul_left _ ha
    unfold a b at *
    linarith only [hs]
  unfold a b at hx
  linarith

def offset (μ : Means) (m : ℕ) : Means where
  rate i := μ.rate (m+i)
  nonneg i := μ.nonneg (m+i)

def joinVec (m t : ℕ) :
    ((Fin m → ℕ) × (Fin t → ℕ)) ≃ (Fin (m+t) → ℕ) where
  toFun v := Fin.append v.1 v.2
  invFun v := (fun i => v (Fin.castAdd t i), fun i => v (Fin.natAdd m i))
  left_inv := by
    intro v
    ext i <;> simp
  right_inv := by
    intro v
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp

theorem join_mass (μ : Means) (v : (Fin m → ℕ) × (Fin t → ℕ)) :
    (productLaw μ (m+t)).mass (joinVec m t v) =
      (productLaw μ m).mass v.1 * (productLaw (offset μ m) t).mass v.2 := by
  simp only [productLaw,Inventory.productMass,Fin.prod_univ_add,joinVec,Equiv.coe_fn_mk]
  simp [offset]

theorem prefix_mul (μ ν : Means) (m t : ℕ) :
    prefixRisk μ ν m * prefixRisk (offset μ m) (offset ν m) t ≤ prefixRisk μ ν (m+t) := by
  let p := productLaw μ m
  let q := productLaw ν m
  let u := productLaw (offset μ m) t
  let v := productLaw (offset ν m) t
  have hp := overlap_hasSum p q
  have ht := overlap_hasSum u v
  have h := hp.mul ht (hp.summable.mul_of_nonneg ht.summable
    (fun x => le_min (p.nonneg x) (q.nonneg x)) (fun x => le_min (u.nonneg x) (v.nonneg x)))
  have H := overlap_hasSum (productLaw μ (m+t)) (productLaw ν (m+t))
  rw [← (joinVec m t).hasSum_iff] at H
  refine hasSum_le ?_ h H
  intro x
  simp only [Function.comp_apply,join_mass]
  exact le_min
    (mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min (u.nonneg _) (v.nonneg _)) (p.nonneg _))
    (mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min (u.nonneg _) (v.nonneg _)) (q.nonneg _))

theorem prefix_lower (μ ν : Means) (t : ℕ) {T : ℝ}
    (hs : (∑ i ∈ range t, energy μ ν i) ≤ T) :
    1 - Real.sqrt (1 - Real.exp (-T)) ≤ prefixRisk μ ν t := by
  have h := affinity_overlap (productLaw μ t) (productLaw ν t)
  rw [product_affinity,sq (Real.exp _),← Real.exp_add] at h
  have hh : (1 - prefixRisk μ ν t)^2 ≤ 1 - Real.exp (-T) :=
    h.trans (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith only [hs])) 1)
  have he := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_sq_eq_abs] at he
  have hx := (le_abs_self _).trans he
  linarith only [hx]

/-- Keeping the exponential gives a positive factor even for a large
finite bound T. The omitted tail is independent of the observed prefix. -/
theorem truncation_exp (μ ν : Means) (m : ℕ) {T : ℝ}
    (h : ∀ t : ℕ, (∑ i ∈ range t, energy μ ν (m+i)) ≤ T) :
    prefixRisk μ ν m * (1 - Real.sqrt (1 - Real.exp (-T))) ≤ limitRisk μ ν ∧
      limitRisk μ ν ≤ prefixRisk μ ν m := by
  refine ⟨le_ciInf fun t => ?_,limit_le_prefix μ ν m⟩
  refine le_trans ?_ (prefix_anti μ ν (show t ≤ m+t by omega))
  refine le_trans ?_ (prefix_mul μ ν m t)
  exact mul_le_mul_of_nonneg_left (prefix_lower (offset μ m) (offset ν m) t (h t))
    (overlap_nonneg _ _)

/-- A finite prefix and any uniform bound T on the remaining partial
energy sums enclose the limit. The estimate allows zero means. -/
theorem truncation (μ ν : Means) (m : ℕ) {T : ℝ}
    (h : ∀ t : ℕ, (∑ i ∈ range t, energy μ ν (m+i)) ≤ T) :
    prefixRisk μ ν m * (1 - Real.sqrt T) ≤ limitRisk μ ν ∧ limitRisk μ ν ≤ prefixRisk μ ν m := by
  obtain ⟨hl,hu⟩ := truncation_exp μ ν m h
  have he : 1 - Real.exp (-T) ≤ T := by linarith [Real.add_one_le_exp (-T)]
  exact ⟨(mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.sqrt_le_sqrt he) 1)
    (overlap_nonneg _ _)).trans hl,hu⟩

end Virial.RandomMatching.Inverse.Noise
