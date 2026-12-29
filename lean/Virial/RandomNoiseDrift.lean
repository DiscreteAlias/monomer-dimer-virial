import Virial.RandomNoiseAmplify
import Virial.RandomNoiseFlat
import Virial.RandomNoiseMean
import Virial.RandomNoiseRate
import Virial.RandomNoiseReduction

/-! The drift of the conditional Poisson means on one accurate exposure, including the coordinate for parallel pairs. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Bass
variable {r n m d N : ℕ} {A U a : ℝ} {u v : Stub n r → Fin d}
  {P : Law (Pairing n r)} {D : EdgeSet n r} {p : Pairing n r} {F : Base r}

theorem reliable_of_stable (hd : 3 ≤ r) (ha : 0 ≤ a) (hu : a ≤ 1)
    (b : Budget n r m A U) (hg : U^7 ≤ root8 n) (ht : ((d:ℝ)+1)*r ≤ A)
    (law : Uniform P u v N) (hp : P.mass p ≠ 0)
    (hs : 2*(n:ℝ) ≤ A*N) (hc : (Fintype.card F.graph.Dart:ℝ) ≤ A) (tr : Traced F u v N)
    (left : Stable u (Equiv.refl _) D a A (tolerance n))
    (right : Stable v p.symm D a A (tolerance n)) :
    reliable u p A (target F hd ha hu) m (allowance d r A n) D := by
  have hA := left.big.le
  have h := law.support hp
  have bal := pop_balance h
  have marked := pop_balance (marked_right h D)
  obtain ⟨hv,w,hw⟩ := dummy_flat law hs
  obtain ⟨q,hq⟩ := marked_flat h D
  let Q := scatter (pooled u D) p
  let cost := 2*U^6/n + 2*U^6/n + amplification d r A * U^2 * tolerance n/n
  have he (i : Fin m) : |(target F hd ha hu).rate i - mean Q i| ≤
      |(model hd F).rate i - mean P i| + cost := by
    have hx := mean_trace b hd hA hq right.classes marked i
    have hy := mean_trace b hd hA hw hv (dummy_balance bal) i
    have hz := trace_error b ht left right (show i.val+1 ≤ m by omega)
    rw [trace_ideal b.hn hd bal a _ (by omega)] at hz
    exact compare_rate (Nat.one_le_cast.mpr (by omega : 1 ≤ 2*(i.val+1)))
      (pow_nonneg ha _) (pow_le_one₀ ha hu) (target_rate F hd ha hu i) hx hy hz
  refine ⟨pooled_large _ left.classes,?_⟩
  have hh := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh.trans ((add_le_add (fit_drift hd b law hA hs hc tr) le_rfl).trans (sum_cost b hA hg))

theorem supported_mono {X : Type} [Fintype X] {S T : Set X} (P : Law X)
    (h : ∀ x, P.mass x ≠ 0 → x ∈ S → x ∈ T) : eventMass P S ≤ eventMass P T := by
  rw [eventMass,eventMass,tsum_fintype,tsum_fintype]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : P.mass x = 0
  · simp [Set.indicator,hx]
  by_cases hs : x ∈ S
  · rw [Set.indicator_of_mem hs,Set.indicator_of_mem (h x hx hs)]
  rw [Set.indicator_of_notMem hs]
  by_cases ht : x ∈ T <;> simp [Set.indicator,ht,P.nonneg]

theorem masks_bound (hd : 3 ≤ r) (ha : 0 ≤ a) (hu : a ≤ 1)
    (hn : 4 ≤ n) (b : Budget n r m A U) (hg : U^7 ≤ root8 n) (ht : ((d:ℝ)+1)*r ≤ A)
    (law : Uniform P u v N) (hp : P.mass p ≠ 0)
    (hs : 2*(n:ℝ) ≤ A*N) (hc : (Fintype.card F.graph.Dart:ℝ) ≤ A) (tr : Traced F u v N)
    (lu : separated u) (lv : separated v)
    (left : Margin u a A (tolerance n)) (right : Margin v a A (tolerance n)) :
    eventMass (marks n r ha) {S | ¬reliable u p A (target F hd ha hu) m (allowance d r A n) S}
      ≤ omission d n := by
  have hz := zero_lt_one.trans_le left.unit
  have hx := accuracy ha hu hd hn hz lu (Equiv.refl _)
  have hy := accuracy ha hu hd hn hz lv p.symm
  rw [omission,two_mul]
  refine le_trans ?_ (add_le_add hx hy)
  refine (supported_mono _ ?_).trans (error_union _ (Set.Subset.refl _))
  intro S hS hbad
  by_contra he
  have h₁ : Accurate u (Equiv.refl _) S a (tolerance n) :=
    Classical.byContradiction fun H => he (Or.inl H)
  have h₂ : Accurate v p.symm S a (tolerance n) :=
    Classical.byContradiction fun H => he (Or.inr H)
  have hs' : S.card = removed n r a := deletion_size hS
  exact hbad (reliable_of_stable hd ha hu b hg ht law hp hs hc tr
    ⟨h₁,left,hs'⟩ ⟨h₂,right,hs'⟩)

end Virial.RandomMatching.Inverse.Noise
