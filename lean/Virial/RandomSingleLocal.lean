import Virial.RandomSingleWindow

/-!
# Recovery under local probabilistic inputs

The only inputs on the law of the actual covering graph are an image
bound for two prescribed sets of stubs and the clean short-cycle
approximation in one logarithmic window. No bound on the hidden order
or distributional hypotheses on other members of the catalogue enter.
-/
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse
open Estimation

variable {n r k : ℕ} {A : ℝ}

/-- A j! allowance covers every bijection onto the target support. -/
def ImageBound (P : Law (Pairing n r)) (A : ℝ) (k : ℕ) :=
  ∀ (s t : Finset (Fin n × Fin r)), s.card = t.card → s.card ≤ k →
    eventMass P {p | s.image p = t} ≤ (s.card.factorial:ℝ) * (A/n)^s.card

theorem ImageBound.sparse {P : Law (Pairing n r)} (hn : 0 < n) (hA : 0 ≤ A)
    (hb : ImageBound P A k) : Sparse P A k := by
  rintro j hj ⟨s,t⟩ ht
  obtain ⟨ha,hb'⟩ := mem_product.mp ht
  have h₁ := (mem_eligibleSets.mp ha).1
  have h₂ := (mem_eligibleSets.mp hb').1
  have he := hb s t (h₁.trans h₂.symm) (h₁.trans_le hj)
  rw [h₁] at he
  have hd : (n.choose j:ℝ) * j.factorial ≤ (n:ℝ)^j := by
    exact_mod_cast (show n.choose j * j.factorial ≤ n^j by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n j)
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (A/n)^j)).trans_eq ?_
  rw [← mul_pow, mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity)]

variable {l : Filter ℕ} {k' : ℕ → ℕ} {P : (n : ℕ) → Law (Pairing n r)}

/-- Local assumptions on an actual law. The index m counts even lengths. -/
structure LocalInput (P : (n : ℕ) → Law (Pairing n r)) (μ : Means) (k : ℕ → ℕ)
    (l : Filter ℕ) : Prop where
  image : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in l, ImageBound (P n) A (k n)
  window : ∃ c : ℝ, 0 < c ∧ ∃ δ : ℕ → ℝ, Tendsto δ l (𝓝 0) ∧
    ∀ᶠ (n : ℕ) in l, ∀ m : ℕ, 2*(m:ℝ) ≤ c * Real.log n →
      eventMass (P n) {p | ¬ CleanSimple p m} ≤ δ n ∧
      NearLaw (P n) (fun p => inventory p m) (productLaw μ m) (δ n)

theorem LocalInput.tight {μ : Means} (law : LocalInput P μ k' l)
    (hr : 3 ≤ r) (hl : l ≤ atTop) (hk : Tendsto (fun n => (k' n:ℝ)/n) l (𝓝 0)) :
    ∃ S : ℝ, 1 ≤ S ∧ TightMass P k' S l := by
  obtain ⟨A,hA,ha⟩ := law.image
  have h : 0 ≤ growth r A := by unfold growth; positivity
  let S := 1 + 2 * growth r A
  have hS : 1 ≤ S := by unfold S; linarith
  refine ⟨S, hS, sparse_tight hA ((sublinear_range hr hl hk).mono (fun _ hn => hn.1))
    ?_ hS (by unfold S; linarith)⟩
  filter_upwards [ha,(eventually_ge_atTop 1).filter_mono hl] with n hn hp
  exact hn.sparse hp hA

theorem local_recovery (hr : 3 ≤ r) (hl : l ≤ atTop)
    (H : ℕ → Profile ((r:ℝ)-1) 1) (h : ℕ)
    (hg : Tendsto k' l atTop) (hk : Tendsto (fun n => (k' n:ℝ)/n) l (𝓝 0))
    (law : LocalInput P (H h).means k' l) :
    Tendsto (fun n => error (fun i => (H i).adj) (fun i => (H i).means)
      (range (n+1)) h (P n) (k' n) (depth n r (k' n)) (fun p => observation p (k' n)))
      l (𝓝 0) := by
  obtain ⟨S,hS,ht⟩ := law.tight hr hl hk
  obtain ⟨c,hc,δ,hδ,ha⟩ := law.window
  have hx := (ha.and (depth_window hr hl hg hk hc)).mono
    (fun n hn => hn.1 (depth n r (k' n)) hn.2)
  exact recover_base hr hl H h P k' hg hk hS ht
    (squeeze_zero' (Eventually.of_forall fun _ => event_nonneg _ _) (hx.mono fun _ h => h.1) hδ)
    δ hδ (hx.mono fun _ h => h.2)

end Virial.RandomMatching.Inverse
