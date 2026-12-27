import Virial.CanonicalBounds
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# From the limiting pressure to fixed cardinalities

Only pointwise pressure convergence at positive activities is needed.
Both the vertex types and the requested matching sizes may vary.
-/

noncomputable section
namespace Virial.Dimer
open Filter Real
open scoped Topology

theorem loss_limit {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) :
    Tendsto (fun j => loss (v j)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => v j + 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hv.eventually (eventually_ge_atTop b)] with j hj
    exact hj.trans (le_add_of_nonneg_right zero_le_one)
  have ha : Tendsto (fun j => log (v j + 1) / (v j + 1)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h1
  have hb : Tendsto (fun j => 1 + 1 / v j) atTop (𝓝 (1 + (0 : ℝ))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hv)
  have hc := ha.mul hb
  rw [zero_mul] at hc
  refine hc.congr' ?_
  filter_upwards [hv.eventually (eventually_gt_atTop 0)] with j hj
  change log (v j + 1) / (v j + 1) * (1 + 1 / v j) = log (v j + 1) / v j
  have hp : 0 < v j + 1 := by positivity
  field_simp <;> ring

/-- One explicit choice of sizes attaining any prescribed nonnegative
covered fraction. No divisibility assumption on the vertex counts. -/
theorem rounded_density {v : ℕ → ℝ} (hv : Tendsto v atTop atTop)
    {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun j => 2 * (⌊p * v j / 2⌋₊ : ℝ) / v j) atTop (𝓝 p) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    filter_upwards [hv.eventually (eventually_gt_atTop 0),
      hv.eventually (eventually_gt_atTop (2 / (p-b)))] with j hj h
    have hu := (div_lt_iff₀ (sub_pos.mpr hb)).mp h
    have hl := Nat.lt_floor_add_one (p * v j / 2)
    apply (lt_div_iff₀ hj).mpr
    linarith only [hl,hu]
  · intro b hb
    filter_upwards [hv.eventually (eventually_gt_atTop 0)] with j hj
    refine lt_of_le_of_lt ((div_le_iff₀ hj).mpr ?_) hb
    have hl := Nat.floor_le (show 0 ≤ p * v j / 2 by positivity)
    linarith only [hl]

private theorem separate {a b e : ℕ → ℝ} {x y : ℝ}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y))
    (he : Tendsto e atTop (𝓝 0)) (h : x < y) :
    ∀ᶠ j in atTop, a j + e j < b j := by
  obtain ⟨c,hc,hc'⟩ := exists_between h
  have ht := ha.add he
  rw [add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hc),hb.eventually (lt_mem_nhds hc')] with j hj hj'
  exact lt_trans hj hj'

variable {W : ℕ → Type*} [∀ j, DecidableEq (W j)]
  (G : ∀ j, SimpleGraph (W j)) (s : ∀ j, Finset (W j)) (i : ℕ → ℕ)

/-- The requested sizes are realized eventually, and their logarithmic
multiplicities per vertex converge to the indicated entropy. -/
def HasCanonicalEntropy (a : ℝ) : Prop :=
  (∀ᶠ j in atTop, 0 < count (G j) (s j) (i j)) ∧
  Tendsto (fun j => specific (G j) (s j) (i j)) atTop (𝓝 a)

variable {P : ℝ → ℝ} {p : ℝ}

theorem cost_limit
    (hP : ∀ t : ℝ, 0 < t → Tendsto (fun j => logPressure (G j) (s j) t) atTop (𝓝 (P t)))
    (hi : Tendsto (fun j => 2 * (i j : ℝ) / (s j).card) atTop (𝓝 p)) (x : ℝ) :
    Tendsto (fun j => cost (G j) (s j) (i j) x) atTop (𝓝 (P (exp x) - p / 2 * x)) := by
  have h : Tendsto (fun j => (i j : ℝ) / (s j).card) atTop (𝓝 (p/2)) := by
    refine (hi.div_const 2).congr' (Eventually.of_forall fun j => ?_)
    change 2 * (i j : ℝ) / (s j).card / 2 = _
    ring
  exact (hP _ (exp_pos x)).sub (h.mul_const x)

variable [∀ j, (G j).LocallyFinite]

/-- A strict limiting minimum suffices, without differentiating finite
pressures or asking that the target size be feasible in advance. -/
theorem canonical_of_minimum
    (hv : Tendsto (fun j => ((s j).card : ℝ)) atTop atTop)
    (hP : ∀ t : ℝ, 0 < t → Tendsto (fun j => logPressure (G j) (s j) t) atTop (𝓝 (P t)))
    (hi : Tendsto (fun j => 2 * (i j : ℝ) / (s j).card) atTop (𝓝 p))
    (x : ℝ) (hmin : ∀ y : ℝ, y ≠ x → P (exp x) - p / 2 * x < P (exp y) - p / 2 * y) :
    HasCanonicalEntropy G s i (P (exp x) - p / 2 * x) := by
  have hc := cost_limit G s i hP hi
  have bounds (d : ℝ) (hd : 0 < d) :
      ∀ᶠ j in atTop, 0 < count (G j) (s j) (i j) ∧
        cost (G j) (s j) (i j) x - d ≤ specific (G j) (s j) (i j) ∧
        specific (G j) (s j) (i j) ≤ cost (G j) (s j) (i j) x := by
    have hu (y : ℝ) (hy : y ≠ x) := separate (hc x) (hc y) (loss_limit hv) (hmin y hy)
    filter_upwards [hu (x + -d) (by linarith),hu (x+d) (by linarith)] with j h₁ h₂
    exact sandwich (G j) (s j) (i j) x d hd h₁ h₂
  refine ⟨(bounds 1 one_pos).mono fun _ h => h.1,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    obtain ⟨u,hu,hu'⟩ := exists_between hb
    filter_upwards [bounds (u-b) (sub_pos.mpr hu),(hc x).eventually (lt_mem_nhds hu')]
      with j h hj
    exact lt_of_lt_of_le (by linarith only [hj]) h.2.1
  · intro b hb
    filter_upwards [bounds 1 one_pos,(hc x).eventually (gt_mem_nhds hb)] with j h hj
    exact h.2.2.trans_lt hj

/-- At zero density the lower bound is integrality. Feasibility follows
from a single pair of activities with increasing limiting pressure. -/
theorem canonical_zero
    (hv : Tendsto (fun j => ((s j).card : ℝ)) atTop atTop)
    (hP : ∀ t : ℝ, 0 < t → Tendsto (fun j => logPressure (G j) (s j) t) atTop (𝓝 (P t)))
    (hi : Tendsto (fun j => 2 * (i j : ℝ) / (s j).card) atTop (𝓝 0))
    (hu : ∃ x : ℝ, P (exp x) < P (exp (x+1)))
    (hz : ∀ b : ℝ, 0 < b → ∃ t : ℝ, 0 < t ∧ P t < b) :
    HasCanonicalEntropy G s i 0 := by
  have hc (x : ℝ) : Tendsto (fun j => cost (G j) (s j) (i j) x) atTop (𝓝 (P (exp x))) := by
    simpa only [zero_div,zero_mul,sub_zero] using cost_limit G s i hP hi x
  obtain ⟨x,hx⟩ := hu
  have hf : ∀ᶠ j in atTop, 0 < count (G j) (s j) (i j) := by
    filter_upwards [separate (hc x) (hc (x+1)) (loss_limit hv) hx] with j hj
    exact feasible (G j) (s j) (i j) x 1 one_pos hj
  refine ⟨hf,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    filter_upwards [hf] with j hj
    exact hb.trans_le (div_nonneg (log_nonneg (by exact_mod_cast (Nat.succ_le_of_lt hj)))
      (Nat.cast_nonneg _))
  · intro b hb
    obtain ⟨t,ht,htb⟩ := hz b hb
    have h := hc (log t)
    rw [exp_log ht] at h
    filter_upwards [hf,h.eventually (gt_mem_nhds htb)] with j hj h'
    exact (specific_le (G j) (s j) hj (log t)).trans_lt h'

end Virial.Dimer
