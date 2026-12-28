import Virial.RandomSteinSmooth
import Virial.RandomCircuit

/-!
# The target count distribution on any finite prefix

The index is the number of edges in the cycle. The law for a simple pairing
has a zero count at two, regardless of the centering term for the logarithm.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inventory
open Stein.Smoothing

variable {n r k m : ℕ}

def productMass (a : Fin k → ℝ) (v : Fin k → ℕ) : ℝ :=
  ∏ i, mass (a i) (v i)

theorem productMass_nonneg {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) (v : Fin k → ℕ) :
    0 ≤ productMass a v := prod_nonneg fun i _ => mass_nonneg (ha i) _

theorem productMass_total (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) :
    HasSum (productMass a) 1 := by
  induction k with
  | zero =>
    simpa [productMass] using (hasSum_fintype (productMass a))
  | succ k ih =>
    let b : Fin k → ℝ := fun i => a i.succ
    have hb (i : Fin k) : 0 ≤ b i := ha i.succ
    have hx := mass_total (a 0)
    have hy := ih b hb
    have ht := hx.mul hy (hx.summable.mul_of_nonneg hy.summable
      (mass_nonneg (ha 0)) (productMass_nonneg hb))
    rw [one_mul] at ht
    let e : ℕ × (Fin k → ℕ) ≃ (Fin (k+1) → ℕ) := Fin.consEquiv (fun _ => ℕ)
    rw [← e.hasSum_iff]
    have hh : productMass a ∘ e =
        fun v => mass (a 0) v.1 * productMass b v.2 := by
      funext v
      change (∏ i, mass (a i) ((Fin.cons (α := fun _ : Fin (k+1) => ℕ) v.1 v.2 : Fin (k+1) → ℕ) i)) = _
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,productMass,b]
    rw [hh]
    exact ht

def parameter (r i : ℕ) : ℝ :=
  if 4 ≤ i ∧ Even i then ((r:ℝ)-1)^i / i else 0

theorem parameter_nonneg (hr : 3 ≤ r) (i : ℕ) : 0 ≤ parameter r i := by
  have h : (0:ℝ) ≤ (r:ℝ)-1 := by
    have hh : (3:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  unfold parameter
  split <;> positivity

abbrev Vector (m : ℕ) := Fin (m+1) → ℕ

def poisson (r m : ℕ) : Vector m → ℝ :=
  productMass fun i => parameter r i.val

theorem poisson_total (hr : 3 ≤ r) (m : ℕ) : HasSum (poisson r m) 1 :=
  productMass_total _ (fun _ => parameter_nonneg hr _)

theorem poisson_nonneg (hr : 3 ≤ r) (v : Vector m) : 0 ≤ poisson r m v :=
  productMass_nonneg (fun _ => parameter_nonneg hr _) v

def observed (m : ℕ) (p : Pairing n r) : Vector m :=
  fun i => (circuits p i.val).card

def extend (v : Vector m) (i : ℕ) : ℝ :=
  if h : i ≤ m then (v ⟨i,Nat.lt_succ_of_le h⟩ : ℝ) else 0

theorem extend_observed (p : Pairing n r) (i : ℕ) (hi : i ≤ m) :
    extend (observed m p) i = circuitCount p i := by
  rw [extend,dif_pos hi]
  rfl

end Virial.RandomMatching.Inventory
