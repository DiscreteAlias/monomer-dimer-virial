import Virial.RandomBicycleRelative
import Virial.RandomBicycleRestrictions

/-! Comparison of the noiseless restriction probability against
the independent slot product. Only the designated stubs need match. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

variable {n d b k N : ℕ} {P : Law (Pairing n d)} {u v : Inverse.Stub n d → Fin b}
  {s : EdgeSet n d}

def permitted (u v : Inverse.Stub n d → Fin b) (q : Pairing n d) (s : EdgeSet n d) :=
  ∀ x ∈ s, v (q x) = u x

def dry (N : ℕ) (u v : Inverse.Stub n d → Fin b) (q : Pairing n d) (s : EdgeSet n d) : ℝ :=
  if permitted u v q s then (N:ℝ)⁻¹ ^ s.card else 0

theorem dry_nonneg (N : ℕ) (u v : Inverse.Stub n d → Fin b) (q : Pairing n d)
    (s : EdgeSet n d) : 0 ≤ dry N u v q s := by
  unfold dry
  split <;> positivity

theorem dry_forbidden (h : Uniform P u v N) {q : Pairing n d} (he : ¬ permitted u v q s) :
    Inverse.Lift.weight P q s = 0 := by
  unfold Inverse.Lift.weight prob expectation
  apply sum_eq_zero
  intro p _
  by_cases hm : P.mass p = 0
  · simp [hm]
  have hn : ¬ Fits (word q s) p := by
    intro hf
    exact he fun x hx => by rw [← (word_fits_iff _ _ _).mp hf x hx,h.support hm]
  simp [hn]

theorem dry_bounds (h : Uniform P u v N) {q : Pairing n d} (he : permitted u v q s)
    (hs : s.card ≤ k) (hn : k ≤ N) :
    ((N:ℝ)-k)^s.card * Inverse.Lift.weight P q s ≤ 1 ∧
    1 ≤ (N:ℝ)^s.card * Inverse.Lift.weight P q s := by
  obtain ⟨p,hp,hq⟩ := h.complete (fun i : ↥s => i.val) (fun i : ↥s => q i.val)
    Subtype.val_injective (q.injective.comp Subtype.val_injective)
    (fun i => (he i.val i.property).symm)
  have hf : Fits (word q s) p :=
    (word_fits_iff _ _ _).mpr fun x hx => hq ⟨x,hx⟩
  have ht := h.bounds p hp s hs hn
  unfold Inverse.Lift.weight at ht ⊢
  simp only [word_eq_of_fits hf] at ht ⊢
  exact ht

theorem dry_estimate (h : Uniform P u v N) (q : Pairing n d) (hs : s.card ≤ k)
    (hn : 2*k < N) (hu : 196*(k:ℝ)^2 ≤ N) :
    Near (4 * loss k N) (Inverse.Lift.weight P q s) (dry N u v q s) := by
  have hz := loss_nonneg k N
  by_cases he : permitted u v q s
  · obtain ⟨h1,h2⟩ := dry_bounds h he hs (by omega)
    have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hK : 2*(k:ℝ) < N := by exact_mod_cast hn
    have h0 : 0 < (N:ℝ)-k := by linarith
    have h3 : (s.card:ℝ) * ((k:ℝ)/(N-k:ℝ)) ≤ 2 * loss k N := by
      rw [loss,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ h0 hN]
      have h4 : (s.card:ℝ) ≤ k := by exact_mod_cast hs
      nlinarith only [mul_le_mul_of_nonneg_right h4 (show 0 ≤ (k:ℝ)*N by positivity),
        mul_le_mul_of_nonneg_left hK.le (sq_nonneg (k:ℝ))]
    have hb := moment_error (by positivity : 0 ≤ (k:ℝ)/(N-k:ℝ)) s.card
      (h3.trans (by linarith [loss_small (by omega : 0 < N) hu]))
    have hb' : (N:ℝ)^s.card ≤ (1 + 4*loss k N) * ((N:ℝ)-k)^s.card := by
      have hh' : (1+(k:ℝ)/(N-k:ℝ))^s.card ≤ 1 + 4*loss k N := by linarith
      have hb'' := mul_le_mul_of_nonneg_right hh' (pow_nonneg h0.le s.card)
      rw [← mul_pow,show (1+(k:ℝ)/(N-k:ℝ))*((N:ℝ)-k) = N by field_simp; ring] at hb''
      exact hb''
    have h5 := (mul_le_mul_of_nonneg_right hb' (show 0 ≤ Inverse.Lift.weight P q s from Inverse.Lift.nonneg P _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity) :
        (1+4*loss k N)*((N:ℝ)-k)^s.card * Inverse.Lift.weight P q s ≤ (1+4*loss k N)*1)
    rw [dry,if_pos he,inv_pow]
    refine ⟨by positivity, ?_⟩
    apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)^s.card by positivity)
    have hx (t : ℝ) : (N:ℝ)^s.card * |t| = |(N:ℝ)^s.card * t| := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < (N:ℝ)^s.card)]
    rw [hx,mul_sub,mul_inv_cancel₀ (by positivity),
      mul_left_comm ((N:ℝ)^s.card) (4*loss k N),mul_inv_cancel₀ (by positivity),abs_le]
    constructor <;> linarith
  · rw [dry_forbidden h he,dry,if_neg he]
    exact Near.self le_rfl (by positivity)

end Virial.RandomMatching.Bicycle
