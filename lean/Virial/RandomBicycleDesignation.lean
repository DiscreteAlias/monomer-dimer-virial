import Virial.RandomBicycleMaskEstimate
import Virial.RandomBicycleRetained

/-! Integrating the mask price over the actual initial lift.
The collision correction is needed even for a fixed rematched subset. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle
open Inverse.Estimation Inverse.Lift Inverse.Noise Stein Forcing

variable {N k b : ℕ} {P : Law (Pairing (sheets N) 9)}
  {u v : Inverse.Stub (sheets N) 9 → Fin b} {s R : EdgeSet (sheets N) 9}

theorem Near.average {α : Type} [Fintype α] (Q : Law α) {a : ℝ} {f g : α → ℝ}
    (h : ∀ i, Near a (f i) (g i)) :
    Near a (expectation Q f) (expectation Q g) :=
  Near.sum fun i _ => (h i).scale (Q.nonneg i)

def assigned (N : ℕ) (q : Pairing (sheets N) 9) (s R : EdgeSet (sheets N) 9)
    (p : Pairing (sheets N) 9) := designation p q s R (removed (sheets N) 9 keep)

def maskTilt (N : ℕ) (q : Pairing (sheets N) 9) (s R : EdgeSet (sheets N) 9)
    (p : Pairing (sheets N) 9) : ℝ :=
  if Fits (word q (s \ R)) p then (50:ℝ)^(2*R.card-(forced p q R).card) else 0

theorem assigned_maskTilt (q p : Pairing (sheets N) 9)
    (hr : R ⊆ s) (hk : s.card ≤ k) (hn : 2*k < N) (hs : 196*(k:ℝ)^2 ≤ N) :
    Near (32 * loss k N) (assigned N q s R p)
      (portion N (s \ R).card R.card * maskTilt N q s R p) := by
  have he : retained p q s R ↔ Fits (word q (s \ R)) p := by
    rw [word_fits_iff]
    exact ⟨fun h x hx => (h x hx).symm,fun h x hx => (h x hx).symm⟩
  unfold assigned designation maskTilt
  by_cases hh : retained p q s R
  · rw [if_pos hh,if_pos (he.mp hh)]
    exact chance_estimate hn hs (by rw [card_sdiff_add_card_eq_card hr]; exact hk)
      (by have := forced_size p q R; omega)
  · rw [if_neg hh,if_neg (mt he.mpr hh),mul_zero]
    exact Near.self le_rfl (mul_nonneg (by norm_num) (loss_nonneg k N))

theorem assigned_estimate (h : Uniform P u v N) (q : Pairing (sheets N) 9)
    (hr : R ⊆ s) (hk : s.card ≤ k) (hn : 2*k < N) (hs : 196*(k:ℝ)^2 ≤ N) :
    Near (280 * loss k N) (expectation P (assigned N q s R))
      (portion N (s \ R).card R.card * dry N u v q (s \ R)) := by
  have hz := loss_nonneg k N
  have hu := loss_small (by omega : 0 < N) hs
  have he : (s \ R) ∪ R = s := sdiff_union_of_subset hr
  have hc : Near (196 * loss k N) (expectation P (maskTilt N q s R))
      (Inverse.Lift.weight P q (s \ R)) := by
    refine ⟨Inverse.Lift.nonneg P _, ?_⟩
    rw [loss,← mul_div_assoc]
    exact collision_error h q sdiff_disjoint (by rw [he]; exact hk) hn hs
  have ha := Near.average P (f := assigned N q s R)
    (g := fun p => portion N (s \ R).card R.card * maskTilt N q s R p)
    (fun p => assigned_maskTilt q p hr hk hn hs)
  have hh : expectation P (fun p => portion N (s \ R).card R.card * maskTilt N q s R p) =
      portion N (s \ R).card R.card * expectation P (maskTilt N q s R) := by
    unfold expectation
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hh] at ha
  have hd := dry_estimate h q ((card_le_card (sdiff_subset : s \ R ⊆ s)).trans hk) hn hs
  have hw : Near (260 * loss k N) (expectation P (assigned N q s R))
      (portion N (s \ R).card R.card * Inverse.Lift.weight P q (s \ R)) :=
    ha.compose (hc.scale (portion_nonneg _ _ _)) (by positivity) (by nlinarith)
  exact hw.compose (hd.scale (portion_nonneg _ _ _)) (by positivity) (by nlinarith)

end Virial.RandomMatching.Bicycle
