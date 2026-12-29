import Virial.RandomBicycleDesignation
import Virial.RandomBicycleWindow

/-! Independent slot law for a fixed injective prescription. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace Virial.RandomMatching.Bicycle
open Inverse.Estimation Inverse.Lift Inverse.Noise Inverse.Bass

variable {n N k b : ℕ} {P : Law (Pairing (sheets N) 9)}
  {u v : Inverse.Stub (sheets N) 9 → Fin b} {s : EdgeSet (sheets N) 9}

def oldPrice (N : ℕ) (u v : Inverse.Stub n 9 → Fin b) (q : Pairing n 9)
    (x : Inverse.Stub n 9) : ℝ :=
  if v (q x) = u x then keep * (N:ℝ)⁻¹ else 0

def slotMass (N : ℕ) (u v : Inverse.Stub n 9 → Fin b) (q : Pairing n 9) (s : EdgeSet n 9) :=
  ∏ x ∈ s, (poolPrice N + oldPrice N u v q x)

theorem slotMass_nonneg (N : ℕ) (u v : Inverse.Stub n 9 → Fin b) (q : Pairing n 9)
    (s : EdgeSet n 9) : 0 ≤ slotMass N u v q s := by
  refine prod_nonneg fun i _ => ?_
  unfold poolPrice oldPrice keep
  split <;> positivity

theorem old_product (u v : Inverse.Stub (sheets N) 9 → Fin b)
    (q : Pairing (sheets N) 9) (s : EdgeSet (sheets N) 9) :
    ∏ x ∈ s, oldPrice N u v q x = keep ^ s.card * dry N u v q s := by
  by_cases h : permitted u v q s
  · rw [dry,if_pos h,← mul_pow,← prod_const]
    exact prod_congr rfl fun x hx => if_pos (h x hx)
  · rw [dry,if_neg h,mul_zero]
    unfold permitted at h
    push Not at h
    obtain ⟨x,hx,he⟩ := h
    exact prod_eq_zero hx (if_neg he)

theorem slotMass_expansion (u v : Inverse.Stub (sheets N) 9 → Fin b)
    (q : Pairing (sheets N) 9) (s : EdgeSet (sheets N) 9) :
    slotMass N u v q s = ∑ R ∈ s.powerset, portion N (s \ R).card R.card * dry N u v q (s \ R) := by
  unfold slotMass
  rw [Finset.prod_add]
  refine sum_congr rfl fun R _ => ?_
  rw [prod_const,old_product,portion]
  ring

theorem local_estimate (h : Uniform P u v N) (q : Pairing (sheets N) 9)
    (hk : s.card ≤ k) (hn : 2*k < N) (hs : 196*(k:ℝ)^2 ≤ N) :
    Near (280 * loss k N)
      (Inverse.Lift.weight (before P keep_pos.le) q s) (slotMass N u v q s) := by
  rw [slotMass_expansion,before,local_probability]
  have he : (expectation P fun p => ∑ R ∈ s.powerset, assigned N q s R p) =
      ∑ R ∈ s.powerset, expectation P (assigned N q s R) := by
    unfold expectation
    simp_rw [mul_sum]
    rw [sum_comm]
  unfold assigned at he
  rw [he]
  exact Near.sum fun R hR => assigned_estimate h q (mem_powerset.mp hR) hk hn hs

theorem nine_local_estimate (F : Base 9) (hF : F.order = 48) :
    ∀ᶠ N in atTop, ∃ (b : ℕ) (u v : Inverse.Stub (sheets N) 9 → Fin b),
      Uniform (canonical F (by decide) (sheets N)) u v N ∧ Nonempty (Ports F N u v) ∧
      ∀ (q : Pairing (sheets N) 9) (s : EdgeSet (sheets N) 9), s.card ≤ 2*order N →
        Near (280 * loss (2*order N) N)
          (Inverse.Lift.weight (beforeNine F N) q s) (slotMass N u v q s) := by
  filter_upwards [window_small] with N hn
  have hf : admissible F (sheets N) := ⟨N,by rw [sheets,hF]; omega⟩
  obtain ⟨L,b,u,v,hp,⟨B⟩⟩ := canonical_lift (by decide : 3 ≤ 9) hf
  have he : 2 * sheets N = F.order*L := by
    simpa [Inverse.Lift.Row,two_mul] using Fintype.card_congr B.chart
  rw [sheets,hF] at he
  have hL : L = N := by omega
  subst L
  exact ⟨b,u,v,hp,⟨B⟩,fun q _ hk => local_estimate hp q hk hn.1 hn.2⟩

end Virial.RandomMatching.Bicycle
