import Virial.ReturnBounds

/-! Explicit scalar residuals, including the zero trial used for easy access bounds. -/
noncomputable section
namespace Virial.FirstReturn

theorem present_eq (z h α β : ℂ) (k T : ℕ) :
    let a := h-α
    let b := z*α-1-k*β
    let w := z*β-α
    present z h α β k T =
      (a + α*b + k*β*w + Complex.I * (a^2 + b^2 + k*w^2 + k*T*β^2) / (2*(z.im : ℂ)),
       (‖a‖^2 + ‖b‖^2 + k*‖w‖^2 + k*T*‖β‖^2)/(2*z.im)) := by
  dsimp only
  unfold present branch
  have hf (j : ℕ) (d : Disk) : (j • d).1 = (j : ℂ)*d.1 := nsmul_eq_mul _ _
  have hs (j : ℕ) (d : Disk) : (j • d).2 = (j : ℝ)*d.2 := nsmul_eq_mul _ _
  apply Prod.ext
  · simp only [Prod.fst_add, hf, atom]
    ring
  · simp only [Prod.snd_add, hs, atom, norm_neg]
    ring

theorem missing_cost {z : ℂ} (hz : 0 < z.im) (h : ℂ) :
    size (missing z h) ≤ ‖h‖ + ‖h‖^2/z.im := by
  simp only [size, missing, atom, one_mul]
  refine (add_le_add (norm_add_le _ _) le_rfl).trans_eq ?_
  simp [norm_pow, Real.norm_of_nonneg hz.le]
  field_simp
  ring

theorem access_cost {M : Model} (hz : 0 < M.z.im) (hα : M.α = 0) (hβ : M.β = 0)
    (n : ℕ) : Coarse M n (‖M.h‖ + (1+‖M.h‖^2)/M.z.im) := by
  constructor
  · exact (missing_cost hz _).trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right (by linarith) hz.le))
  intro k _
  rw [hα,hβ]
  have he : present M.z M.h 0 0 k n = missing M.z M.h + atom M.z.im 0 (-1) := by
    have ha : atom M.z.im 0 0 = 0 := by apply Prod.ext <;> simp [atom]
    simp [present, branch, missing, ha]
  rw [he]
  let d := missing M.z M.h
  let e := atom M.z.im 0 (-1)
  have hh : size d ≤ ‖M.h‖ + ‖M.h‖^2/M.z.im := missing_cost hz _
  have hv : e.2 + e.2 = (1:ℝ)/M.z.im := by
    simp [e, atom]
    field_simp
    ring
  change ‖d.1+e.1‖ + (d.2+e.2) ≤ _
  rw [add_div]
  unfold size at hh
  have ht : ‖e.1‖ = e.2 := atom_zero hz _
  linarith only [ht, hv, hh, norm_add_le d.1 e.1]

end Virial.FirstReturn
