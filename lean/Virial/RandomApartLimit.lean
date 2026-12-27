import Virial.RandomApartBound
import Virial.RandomClean

/-!
# Disjoint selection counts factor in the limit

The comparison error tends to zero even before proving that the
individual means of the two selections have limits.
-/
noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching

abbrev SelFamily (r : ℕ) := ∀ n, Selection n r
variable {r a b : ℕ}

theorem loss_limit (_hr : 0 < r) (a b : ℕ) :
    Tendsto (fun n => loss n r a b) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((a:ℝ)*b/r) / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine h.congr' (Eventually.of_forall fun n => ?_)
  unfold loss
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem apart_error (hr : 3 ≤ r) (F G : SelFamily r)
    (lf : ∀ n, LocalSel (F n)) (lg : ∀ n, LocalSel (G n))
    (hf : ∀ n p, F n p ⊆ eligiblePairs p a) (hg : ∀ n p, G n p ⊆ eligiblePairs p b) :
    Tendsto (fun n => pairAvg (fun p => apart (F n p) (G n p)) -
      selMean (G n) * selMean (F n)) atTop (𝓝 0) := by
  have ht := loss_limit (by omega : 0 < r) a b
  have hA : Tendsto (fun n => 2 * (loss n r a b * occMean n r b) * occMean n r a)
      atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero,occMean] using
      (((ht.mul (occSeries_limit hr b)).const_mul 2).mul (occSeries_limit hr a))
  obtain ⟨M,hM⟩ := bdd_apart hr F G hf hg 1
  have hb : ∀ᶠ n in atTop, pairAvg (fun p => apart (F n p) (G n p)) ≤ M := by
    filter_upwards [hM] with n hn
    simp only [pow_one] at hn
    exact (pairAvg_mono (fun _ => le_abs_self _)).trans hn
  have hB := ht.mul_const M
  rw [zero_mul] at hB
  have low := hA.neg
  rw [neg_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low hB ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hl := (apart_bounds hn (by omega : 0 < r) (lf n) (lg n) (hf n) (hg n)).1
    have hO : 0 ≤ occMean n r b := pairAvg_nonneg fun _ => Nat.cast_nonneg _
    have he := mul_le_mul_of_nonneg_left (selMean_le (hf n))
      (by unfold loss; positivity : 0 ≤ 2 * (loss n r a b * occMean n r b))
    change -(2 * (loss n r a b * occMean n r b) * occMean n r a) ≤ _
    linarith only [hl,he]
  · filter_upwards [eventually_gt_atTop 0,hb] with n hn hm
    have hu := (apart_bounds hn (by omega : 0 < r) (lf n) (lg n) (hf n) (hg n)).2
    have he := mul_le_mul_of_nonneg_left hm (by unfold loss; positivity : 0 ≤ loss n r a b)
    change _ ≤ loss n r a b * M
    linarith only [hu,he]

def cMean (n r d : ℕ) : ℝ := pairAvg (fun p : Pairing n r => circuitCount p d)
def cutMean (n r d t : ℕ) : ℝ := pairAvg (fun p : Pairing n r =>
  apart (circuits p d) (eligiblePairs p t))

theorem cut_error (hr : 3 ≤ r) (d t : ℕ) :
    Tendsto (fun n => cutMean n r d t - occMean n r t * cMean n r d) atTop (𝓝 0) :=
  apart_error (a := d) (b := t) hr (fun _ p => circuits p d) (fun _ p => eligiblePairs p t)
    (fun n => local_circuit n r d) (fun n => local_eligible n r t)
    (fun _ p => circuits_sub p d) (fun _ _ => Subset.rfl)

theorem circuit_apart_error (hr : 3 ≤ r) (d : ℕ) :
    Tendsto (fun n => pairAvg (fun p : Pairing n r => apart (circuits p d) (circuits p d)) -
      cMean n r d * cMean n r d) atTop (𝓝 0) :=
  apart_error (a := d) (b := d) hr (fun _ p => circuits p d) (fun _ p => circuits p d)
    (fun n => local_circuit n r d) (fun n => local_circuit n r d)
    (fun _ p => circuits_sub p d) (fun _ p => circuits_sub p d)

end Virial.RandomMatching
