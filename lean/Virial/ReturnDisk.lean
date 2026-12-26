import Virial.Green
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A local form of the centered resolvent estimate

On each oriented edge track a complex Wronskian and the imaginary flux
of the error. They telescope with opposite signs at the two ends of
every edge. This avoids any finite-support assumption on the actual
resolvent column and retains the phase of the boundary residual.
-/

noncomputable section
open scoped ComplexConjugate
namespace Virial.FirstReturn

abbrev Disk := ℂ × ℝ

def scale (f : ℂ) (d : Disk) : Disk := (f^2 * d.1, ‖f‖^2 * d.2)

def atom (η : ℝ) (f r : ℂ) : Disk :=
  (f*r + Complex.I*r^2 / (2*(η : ℂ)), ‖r‖^2 / (2*η))

def flow (u v : ℂ) := (v * conj u).im

/-- Actual and trial values at the node and at its parent respectively. -/
def Cover (u v f p : ℂ) (d : Disk) : Prop :=
  ‖u*p - v*f + d.1‖ ≤ d.2 + flow (u-f) (v-p)

variable {u v f p z r : ℂ} {d e : Disk} {η : ℝ}

theorem scale_atom (η : ℝ) (x f r : ℂ) :
    scale x (atom η f r) = atom η (x*f) (x*r) := by
  apply Prod.ext <;> simp only [scale, atom, norm_mul, mul_pow] <;> ring

theorem scale_add (x : ℂ) (a b : Disk) :
    scale x (a+b) = scale x a + scale x b := by
  apply Prod.ext <;> simp [scale, mul_add]

theorem scale_scale (x y : ℂ) (a : Disk) :
    scale x (scale y a) = scale (x*y) a := by
  apply Prod.ext <;> simp [scale, mul_pow, mul_assoc]

theorem flow_swap (a b : ℂ) : flow a b = -flow b a := by
  simp [flow, Complex.mul_im]
  ring

theorem flow_balance (z u v r : ℂ) (h : z*u = v-r) :
    flow u v = z.im * ‖u‖^2 + flow u r := by
  rw [show v = z*u+r by rw [h, sub_add_cancel]]
  simp only [flow, add_mul, Complex.add_im, mul_assoc, Complex.mul_conj,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_eq_norm_sq]
  ring

/-- Completing the square gives the factor 1/(2η), including its phase. -/
theorem centered (hη : 0 < η) (x r : ℂ) :
    ‖-x*r + Complex.I*r^2 / (2*(η : ℂ))‖ ≤
      ‖r‖^2 / (2*η) + (η*‖x‖^2 + flow x r) := by
  let b := Complex.I*r / (2*(η : ℂ))
  have hs : η*‖x-b‖^2 = η*‖x‖^2 + flow x r + ‖r‖^2/(4*η) := by
    have hcast : (2 : ℂ)*(η : ℂ) = ((2*η : ℝ) : ℂ) := by push_cast; rfl
    simp only [b, hcast, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, flow,
      Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.div_ofReal_re, Complex.div_ofReal_im]
    field_simp
    <;> ring
  rw [show -x*r + Complex.I*r^2 / (2*(η : ℂ)) = -(x-b)*r by unfold b; ring,
    norm_mul, norm_neg]
  have ht : 0 ≤ (2*η*‖x-b‖ - ‖r‖)^2 / (4*η) := by positivity
  have he : (2*η*‖x-b‖ - ‖r‖)^2 / (4*η) =
      η*‖x-b‖^2 - ‖x-b‖*‖r‖ + ‖r‖^2/(4*η) := by field_simp; ring
  rw [he] at ht
  have hd : ‖r‖^2 / (2*η) = 2 * (‖r‖^2/(4*η)) := by field_simp; ring
  linarith only [hs, ht, hd]

theorem Cover.enlarge (h : Cover u v f p d) (he : ‖e.1‖ ≤ e.2) :
    Cover u v f p (d+e) := by
  unfold Cover at *
  simp only [Prod.fst_add, Prod.snd_add, ← add_assoc]
  exact (norm_add_le _ _).trans ((add_le_add h he).trans_eq (add_right_comm _ _ _))

theorem Cover.terminal (hz : 0 < z.im) (h : z.im * ‖u‖^2 ≤ flow u v) (p : ℂ) :
    Cover u v 0 p (atom z.im 0 (-p)) := by
  have ht := centered hz u (-p)
  simp only [neg_sq, norm_neg, mul_neg, neg_neg, flow, neg_mul, Complex.neg_im] at ht
  simp only [Cover, atom, neg_sq, norm_neg, zero_mul, mul_zero, zero_add, sub_zero,
    flow, sub_mul, Complex.sub_im]
  unfold flow at h
  linarith only [h, ht]

theorem Cover.node {ι : Type*} (s : Finset ι) (a b : ι → ℂ) (D : ι → Disk)
    (hz : 0 < z.im) (hu : z*u = v + ∑ i ∈ s, a i)
    (hf : z*f = p + (∑ i ∈ s, b i) + r)
    (hc : ∀ i ∈ s, Cover (a i) u (b i) f (D i)) :
    Cover u v f p (atom z.im f r + ∑ i ∈ s, D i) := by
  have hsum := (norm_sum_le s (fun i => a i*f - u*b i + (D i).1)).trans
    (Finset.sum_le_sum hc)
  have hfl : flow (u-f) (v-p) =
      z.im * ‖u-f‖^2 + flow (u-f) r + ∑ i ∈ s, flow (a i-b i) (u-f) := by
    have h := flow_balance z (u-f) (v-p + ∑ i ∈ s, (a i-b i)) r (by
      rw [mul_sub, hu, hf, Finset.sum_sub_distrib]; ring)
    have he : flow (u-f) (v-p + ∑ i ∈ s, (a i-b i)) =
        flow (u-f) (v-p) - ∑ i ∈ s, flow (a i-b i) (u-f) := by
      simp_rw [show ∀ i, flow (a i-b i) (u-f) = -flow (u-f) (a i-b i)
        from fun _ => flow_swap _ _]
      simp only [flow, add_mul, Finset.sum_mul, Complex.im_sum, Complex.add_im,
        Finset.sum_neg_distrib, sub_neg_eq_add]
    linarith only [h, he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_add_distrib] at hsum
  unfold Cover
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, atom]
  rw [hfl, show u*p - v*f + (f*r + Complex.I*r^2 / (2*(z.im : ℂ)) + ∑ i ∈ s, (D i).1) =
      ((∑ i ∈ s, a i)*f - u*(∑ i ∈ s, b i) + ∑ i ∈ s, (D i).1) +
        (-(u-f)*r + Complex.I*r^2 / (2*(z.im : ℂ))) by
          linear_combination f * hu - u * hf]
  exact (norm_add_le _ _).trans ((add_le_add hsum (centered hz (u-f) r)).trans_eq (by ring))

end Virial.FirstReturn
