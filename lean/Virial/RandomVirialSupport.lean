import Virial.RandomVirialMass

/-!
# The limiting virial law has unbounded support and a positive lower bound

The order-two term forces a uniform lower bound. At order four, a
single finite Poisson inventory above any threshold gives positive
upper-tail probability. The prefix maxima are increasing, so this
probability persists in the limiting law.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inventory

variable {r : ℕ}

theorem virialCDF_le_prefix (hr : 3 ≤ r) (x : ℝ) (b : ℕ) :
    virialCDF r x ≤ finiteVirialCDF r (b+2) x := by
  have h : BddBelow (Set.range (fun a : ℕ => finiteVirialCDF r (a+2) x)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨a,rfl⟩
    exact (poissonEvent_bounds hr _).1
  exact ciInf_le h b

theorem virialCDF_zero_below (hr : 3 ≤ r) {x : ℝ} (hx : x < virialFloor r) :
    virialCDF r x = 0 := by
  have hz (v : Vector 2) : (if virialPrefix r 2 (extend v) ≤ x then poisson r 2 v else 0) = 0 := by
    split
    · rename_i h
      exact le_antisymm (le_of_not_gt (fun hp =>
        hx.not_ge ((virialPrefix_floor_poisson hr le_rfl hp).trans h))) (poisson_nonneg hr v)
    · rfl
  have h : finiteVirialCDF r 2 x = 0 := by
    simp only [finiteVirialCDF,poissonEvent,hz,tsum_zero]
  refine le_antisymm ((virialCDF_le_prefix hr x 0).trans_eq h) ?_
  rw [← virialEvent_cdf hr x]
  exact (virialEvent_bounds hr _).1

theorem virialCDF_lt_one (hr : 3 ≤ r) (x : ℝ) : virialCDF r x < 1 := by
  obtain ⟨v,hv,hx⟩ := virialPrefix_unbounded hr x
  let P := fun z : Vector 4 => x < virialPrefix r 4 (extend z)
  have ht : 0 < finiteVirialEvent r 4 (fun y => x < y) := by
    have hh := (poisson_event_summable hr P).sum_le_tsum ({v} : Finset (Vector 4))
      (fun w _ => by split <;> exacts [poisson_nonneg hr w,le_rfl])
    rw [sum_singleton,if_pos (show P v from hx)] at hh
    exact hv.trans_le hh
  have he := finite_event_add hr 4 (fun y => y ≤ x) (fun y => x < y)
    (fun _ h h' => h'.not_ge h)
  have hf : (fun y : ℝ => y ≤ x ∨ x < y) = (fun _ => True) := by
    funext y
    exact propext (iff_true_intro (le_or_gt y x))
  have h₀ : finiteVirialEvent r 4 (fun _ => True) = 1 := by
    simp only [finiteVirialEvent,poissonEvent,if_true,(poisson_total hr 4).tsum_eq]
  rw [hf,h₀] at he
  refine lt_of_le_of_lt (virialCDF_le_prefix hr x 2) ?_
  change finiteVirialEvent r 4 (fun y => y ≤ x) < 1
  linarith only [ht,he]

theorem virialMass_zero_below (hr : 3 ≤ r) {x : ℝ} (hx : x < virialFloor r) :
    virialMass r x = 0 := by
  have h := virialMass_cdf hr x
  have hh := h.summable.sum_le_tsum ({x} : Finset ℝ) (fun y _ => by
    split <;> exacts [virialMass_nonneg hr y,le_rfl])
  rw [sum_singleton,if_pos le_rfl,h.tsum_eq,virialCDF_zero_below hr hx] at hh
  exact le_antisymm hh (virialMass_nonneg hr x)

theorem virialMass_unbounded (hr : 3 ≤ r) (x : ℝ) :
    ∃ y : ℝ, x < y ∧ 0 < virialMass r y := by
  by_contra! h
  have he : (fun y => if y ≤ x then virialMass r y else 0) = virialMass r := by
    funext y
    by_cases hy : y ≤ x
    · rw [if_pos hy]
    · rw [if_neg hy]
      exact le_antisymm (virialMass_nonneg hr y) (h y (lt_of_not_ge hy))
  have hc := virialMass_cdf hr x
  rw [he] at hc
  exact (virialCDF_lt_one hr x).ne (hc.unique (virialMass_total hr))

end Virial.RandomMatching.Inventory
