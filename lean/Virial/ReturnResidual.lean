import Virial.ReturnFlux

/-!
# Two trial levels at a cut bridge

The upper bound T is per child, so the padded grandchild count is k*T.
It may depend on the first visit to the target block but need not depend
on any of the intervening internal paths.
-/
noncomputable section
open Virial.Spectral
namespace Virial.FirstReturn

def missing (z h : ℂ) := atom z.im 1 h

def branch (z α β : ℂ) (k T : ℕ) : Disk :=
  atom z.im α (z*α - 1 - k*β) + k •
    (atom z.im β (z*β - α) + T • atom z.im 0 (-β))

def present (z h α β : ℂ) (k T : ℕ) : Disk :=
  atom z.im 1 (h-α) + branch z α β k T

def size (d : Disk) := ‖d.1‖ + d.2

theorem scale_nat (x : ℂ) (k : ℕ) (d : Disk) :
    scale x (k • d) = k • scale x d := by
  induction k with
  | zero => simp [scale]
  | succ k ih => rw [succ_nsmul, scale_add, ih, succ_nsmul]

theorem scale_sum {ι : Type*} (s : Finset ι) (x : ℂ) (d : ι → Disk) :
    scale x (∑ i ∈ s, d i) = ∑ i ∈ s, scale x (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scale]
  | @insert i s hi ih => rw [Finset.sum_insert hi, scale_add, ih, Finset.sum_insert hi]

theorem atom_zero {η : ℝ} (hη : 0 < η) (b : ℂ) :
    ‖(atom η 0 b).1‖ = (atom η 0 b).2 := by
  simp [atom, norm_mul, norm_div, norm_pow, Real.norm_of_nonneg hη.le]

theorem Cover.pad {u v f p : ℂ} {d e : Disk} {k T : ℕ}
    (hc : Cover u v f p (d + k • e)) (hk : k ≤ T) (he : ‖e.1‖ ≤ e.2) :
    Cover u v f p (d + T • e) := by
  induction T, hk using Nat.le_induction with
  | base => exact hc
  | succ i _ ih => rw [succ_nsmul, ← add_assoc]; exact ih.enlarge he

variable {V : Type*} [DecidableEq V] {C : List V → Finset V}
  {z : ℂ} {u : TreeSpace V} {D T : ℕ}

theorem Solution.trial_level (hu : Solution C z u) (hd : ∀ l, (C l).card ≤ D)
    (l : List V) (ht : (C l).card ≤ T) (a b : ℂ) :
    Cover (u l) (prior C u l) b a
      (atom z.im b (z*b-a) + T • atom z.im 0 (-b)) := by
  apply Cover.pad (k := (C l).card) _ ht (atom_zero hu.upper _).le
  rw [← Finset.sum_const]
  apply Cover.node (C l) (fun x => u (x::l)) (fun _ => 0)
    (fun _ => atom z.im 0 (-b)) hu.upper (hu.eqn l) (by simp)
  intro x hx
  simpa only [prior_child hx] using hu.terminal hd (x::l) b

/-- A real available child is controlled using the actual branching of
the path tree. Its parent contributes the additional atom in present. -/
theorem Solution.cut_child (hu : Solution C z u) (hd : ∀ l, (C l).card ≤ D)
    (l : List V) (ht : ∀ x ∈ C l, (C (x::l)).card ≤ T) (f α β : ℂ) :
    Cover (u l) (prior C u l) (f*α) f
      (scale f (branch z α β (C l).card T)) := by
  unfold branch
  rw [scale_add, scale_nat, scale_add, scale_nat, scale_atom, scale_atom, scale_atom,
    mul_zero, mul_neg, ← Finset.sum_const]
  refine Cover.node (C l) (fun x => u (x::l)) (fun _ => f*β)
    (fun _ => atom z.im (f*β) (f*(z*β-α)) + T • atom z.im 0 (-(f*β)))
    hu.upper (hu.eqn l) ?_ ?_
  · rw [Finset.sum_const, nsmul_eq_mul]
    ring
  · intro x hx
    rw [show f*(z*β-α) = z*(f*β) - f*α by ring]
    simpa only [prior_child hx] using hu.trial_level hd (x::l) (ht x hx) (f*α) (f*β)

end Virial.FirstReturn
