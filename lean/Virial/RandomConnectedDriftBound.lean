import Virial.RandomConnectedPoincareStep

/-!
# Variance and absolute centered drift from same-class transposition costs
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}
  {s t : EdgeSet n r} {x y : Stub n r} {p q : Pairing n r}

variable {D : ℕ} {u v : Stub n r → Fin D} {w B : ℝ}

theorem reveal_bound (hP : Blocks P A)
    (hw : ∀ p, P.mass p = if ∀ i, v (p i) = u i then w else 0)
    (f : Pairing n r → ℝ)
    (hb : ∀ x y, u y = u x → expectation P (impact f x y) ≤ B) (s : EdgeSet n r) :
    expectation P (fun p => (reveal P s f p)^2) ≤ (expectation P f)^2 + s.card * B := by
  induction s using Finset.induction_on with
  | empty =>
    have he (p : Pairing n r) : reveal P ∅ f p = expectation P f := by
      simp [reveal,refreshed,word,force]
    simp only [he,avg_const,card_empty,Nat.cast_zero,zero_mul,add_zero,le_refl]
  | @insert x s hx ih =>
    rw [reveal_sq hP (subset_insert x s),card_insert_of_notMem hx]
    refine (add_le_add ih (one_reveal hP hw hx f (hb x))).trans_eq ?_
    push_cast
    ring

theorem variance_bound (hP : Blocks P A)
    (hw : ∀ p, P.mass p = if ∀ i, v (p i) = u i then w else 0)
    (f : Pairing n r → ℝ)
    (hb : ∀ x y, u y = u x → expectation P (impact f x y) ≤ B) :
    expectation P (fun p => (f p - expectation P f)^2) ≤ (n:ℝ)*r*B := by
  have ha (p q : Pairing n r) : reset p univ q = p := by
    apply Equiv.ext
    exact fun x => (word_fits_iff p _ univ).mp
      (force_fits _ (consistent_of_fits (word_self p _)) q) x (mem_univ _)
  have he (p : Pairing n r) : reveal P univ f p = f p := by
    change expectation P (fun q => f (reset p univ q)) = _
    simp only [ha,avg_const]
  have hu := reveal_bound hP hw f hb univ
  simp only [he,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at hu
  let c := expectation P f
  calc
    _ = expectation P (fun p => (f p)^2) + expectation P (fun _ => c^2) -
      2*c*expectation P f := by
        change expectation P (fun p => (f p-c)^2) = _
        simp only [expectation,← sum_add_distrib,mul_sum,← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by rw [avg_const]; unfold c; linarith

theorem drift_bound (hP : Blocks P A)
    (hw : ∀ p, P.mass p = if ∀ i, v (p i) = u i then w else 0)
    (i j : Fin m)
    (hb : ∀ x y, u y = u x → expectation P (impact (signedDrift P i j) x y) ≤ B) :
    (expectation P (fun p => |signedDrift P i j p - excess P i j|))^2 ≤ (n:ℝ)*r*B := by
  refine (avg_square _ _).trans ?_
  simp only [sq_abs,← drift_mean hP i j]
  exact variance_bound hP hw _ hb

end Window
end Virial.RandomMatching.Connected
