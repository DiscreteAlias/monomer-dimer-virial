import Virial.RandomExchange

/-! A radial eigenfunction is determined by its value at full overlap. -/
noncomputable section
open Finset
namespace Virial.RandomMatching

private theorem walk_zero {N n : ℕ} (hn : 2*n ≤ N) {a : ℝ} {h : ℕ → ℝ}
    (hz : h n = 0) (he : ∀ t, t ≤ n → walk N n h t = a * h t) :
    ∀ t, t ≤ n → h t = 0 := by
  suffices ha : ∀ d t : ℕ, n-t = d → t ≤ n → h t = 0 from fun t ht => ha _ t rfl ht
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro t ht htn
    by_cases et : t = n
    · rw [et, hz]
    have hs : h (t+1) = 0 := ih _ (by omega : n-(t+1) < d) (t+1) rfl (by omega)
    have hu : ((n:ℝ) - ↑(t+1 : ℕ))^2 * (h (t+1+1) - h (t+1)) = 0 := by
      by_cases e : t+1 = n
      · rw [e, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul]
      · rw [ih _ (by omega : n-(t+1+1) < d) _ rfl (by omega), hs, sub_zero, mul_zero]
    have hf := he (t+1) (by omega)
    rw [walk, hu, zero_add, hs, Nat.add_sub_cancel, sub_zero, mul_zero] at hf
    have hN : 2 * (n : ℝ) ≤ N := by exact_mod_cast hn
    have ht' : (0:ℝ) < ↑(t+1 : ℕ) := by positivity
    have hp : (0:ℝ) < ↑(t+1 : ℕ) * ((N:ℝ) - 2*n + ↑(t+1 : ℕ)) :=
      mul_pos ht' (by linarith)
    exact (mul_eq_zero.mp hf).resolve_left hp.ne'

theorem walk_proportional {N n : ℕ} (hn : 2*n ≤ N) {a : ℝ} {f g : ℕ → ℝ}
    (hf : ∀ t, t ≤ n → walk N n f t = a * f t)
    (hg : ∀ t, t ≤ n → walk N n g t = a * g t)
    {t : ℕ} (ht : t ≤ n) : g n * f t = f n * g t := by
  refine sub_eq_zero.mp (walk_zero hn (h := fun u => g n * f u - f n * g u)
    (a := a) (by ring) ?_ t ht)
  intro u hu
  have h₁ := hf u hu
  have h₂ := hg u hu
  unfold walk at *
  linear_combination g n * h₁ - f n * h₂

theorem recover_level {n q j : ℕ} (hq : 2 ≤ q) (hj : j ≤ n) (b : ℕ → ℝ)
    (he : ∀ i, i+1 ≤ n → rate ((q+1)*n) (i+1) * (b i - b (i+1)) =
      -rate ((q+1)*n) j * b (i+1)) :
    coord n q b j = b n := by
  have hr : ∀ i, i ≤ n → b i = b n * level n j q i := by
    suffices ha : ∀ d i : ℕ, n-i = d → i ≤ n → b i = b n * level n j q i from
      fun i hi => ha _ i rfl hi
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i hi hin
      by_cases e : i = n
      · rw [e, level_end hq hj, mul_one]
      have h : i+1 ≤ n := by omega
      have x := ih _ (by omega : n-(i+1) < d) (i+1) rfl h
      have y := he i h
      rw [x] at y
      apply mul_left_cancel₀ (rate_pos hq h).ne'
      linear_combination y - b n * level_step hq h hj
  have ht := coord_unique hq b (fun s => if s = j then b n else 0) (by
    intro i hi
    rw [hr i hi, sum_eq_single_of_mem j (mem_range.mpr (by omega : j < n+1))]
    · simp
    · intro s _ hsj
      simp [hsj]) j hj
  simpa only [if_pos rfl] using ht

end Virial.RandomMatching
