import Virial.RandomMomentSpace

/-! Bounds in every fixed moment are stable under polynomial operations. -/
noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching

variable {r : ℕ} {f g : Obs r}

theorem Bdd.congr (hf : Bdd f) (he : ∀ᶠ n in atTop, ∀ p, f n p = g n p) : Bdd g := by
  intro k
  obtain ⟨M,hM⟩ := hf k
  refine ⟨M, ?_⟩
  filter_upwards [hM,he] with n hn h
  simp only [← h]
  exact hn

theorem Bdd.mono (hg : Bdd g) (he : ∀ᶠ n in atTop, ∀ p, |f n p| ≤ |g n p|) : Bdd f := by
  intro k
  obtain ⟨M,hM⟩ := hg k
  refine ⟨M, ?_⟩
  filter_upwards [hM,he] with n hn h
  exact (pairAvg_mono (fun p => pow_le_pow_left₀ (abs_nonneg _) (h p) k)).trans hn

theorem bdd_const (x : ℝ) : Bdd (r := r) (fun _ _ => x) :=
  fun k => ⟨|x|^k, Eventually.of_forall fun n => (pairAvg_const n r _).le⟩

theorem bdd_tendsto {u : ℕ → ℝ} {x : ℝ} (hu : Tendsto u atTop (𝓝 x)) :
    Bdd (r := r) (fun n _ => u n) := by
  apply (bdd_const (|x|+1)).mono
  filter_upwards [hu.abs.eventually (gt_mem_nhds (by linarith : |x| < |x|+1))] with n hn
  exact fun _ => hn.le.trans (le_abs_self _)

theorem Bdd.add (hf : Bdd f) (hg : Bdd g) : Bdd (fun n p => f n p + g n p) := by
  intro k
  obtain ⟨M,hM⟩ := hf k
  obtain ⟨N,hN⟩ := hg k
  refine ⟨2^k * (M+N), ?_⟩
  filter_upwards [hM,hN] with n hm hn
  calc
    _ ≤ pairAvg (fun p => (2:ℝ)^k * (|f n p|^k + |g n p|^k)) := by
      apply pairAvg_mono
      intro p
      have aux (a b : ℝ) : |a+b|^k ≤ 2^k*(|a|^k+|b|^k) := by
        rcases le_total |a| |b| with h|h
        · refine (pow_le_pow_left₀ (abs_nonneg _) (show |a+b| ≤ 2*|b| by
            linarith [abs_add_le a b]) k).trans ?_
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
        · refine (pow_le_pow_left₀ (abs_nonneg _) (show |a+b| ≤ 2*|a| by
            linarith [abs_add_le a b]) k).trans ?_
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
      exact aux _ _
    _ ≤ _ := by
      rw [pairAvg_mul, pairAvg_add]
      exact mul_le_mul_of_nonneg_left (add_le_add hm hn) (by positivity)

theorem Bdd.neg (hf : Bdd f) : Bdd (fun n p => -f n p) :=
  hf.mono (Eventually.of_forall fun _ _ => (abs_neg _).le)

theorem Bdd.sub (hf : Bdd f) (hg : Bdd g) : Bdd (fun n p => f n p - g n p) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Bdd.pow (hf : Bdd f) (m : ℕ) : Bdd (fun n p => f n p ^ m) := by
  intro k
  simpa only [pow_mul, abs_pow] using hf (m*k)

theorem Bdd.mul (hf : Bdd f) (hg : Bdd g) : Bdd (fun n p => f n p * g n p) := by
  apply ((hf.pow 2).add (hg.pow 2)).mono
  refine Eventually.of_forall fun n p => ?_
  rw [abs_mul, abs_of_nonneg (add_nonneg (sq_nonneg (f n p)) (sq_nonneg (g n p)))]
  nlinarith [sq_nonneg (|f n p| - |g n p|), sq_abs (f n p), sq_abs (g n p),
    sq_nonneg (f n p), sq_nonneg (g n p)]

theorem bdd_sum {ι : Type*} (s : Finset ι) (f : ι → Obs r)
    (h : ∀ i ∈ s, Bdd (f i)) : Bdd (fun n p => ∑ i ∈ s, f i n p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (bdd_const (r := r) 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Tiny.congr (hf : Tiny f) (h : ∀ᶠ n in atTop, ∀ p, f n p = g n p) : Tiny g := by
  apply Tendsto.congr' _ hf
  filter_upwards [h] with n hn
  simp only [hn]

theorem tiny_tendsto {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tiny (r := r) (fun n _ => u n) := by
  simpa [Tiny] using hu.abs

theorem Tiny.mono (hg : Tiny g) (he : ∀ᶠ n in atTop, ∀ p, |f n p| ≤ |g n p|) : Tiny f := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hg (Eventually.of_forall fun n => pairAvg_nonneg fun p => abs_nonneg _) ?_
  exact he.mono fun _ hn => pairAvg_mono hn

theorem Tiny.add (hf : Tiny f) (hg : Tiny g) : Tiny (fun n p => f n p + g n p) := by
  have h := Tendsto.add hf hg
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => pairAvg_nonneg fun p => abs_nonneg _) ?_
  refine Eventually.of_forall fun n => ?_
  rw [← pairAvg_add]
  exact pairAvg_mono fun _ => abs_add_le _ _

theorem Tiny.neg (hf : Tiny f) : Tiny (fun n p => -f n p) :=
  hf.mono (Eventually.of_forall fun _ _ => (abs_neg _).le)

theorem Tiny.sub (hf : Tiny f) (hg : Tiny g) : Tiny (fun n p => f n p - g n p) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem tiny_sum {ι : Type*} (s : Finset ι) (f : ι → Obs r)
    (h : ∀ i ∈ s, Tiny (f i)) : Tiny (fun n p => ∑ i ∈ s, f i n p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tiny_tendsto (r := r) (u := fun _ => 0) tendsto_const_nhds)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Tiny.mul (he : Tiny f) (hf : Bdd f) (hg : Bdd g) :
    Tiny (fun n p => f n p * g n p) := by
  obtain ⟨M,hM⟩ := (hf.mul (hg.pow 2)) 1
  simp only [pow_one] at hM
  apply tendsto_order.2
  refine ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le (pairAvg_nonneg fun _ => abs_nonneg _), fun b hb => ?_⟩
  let t := b / (|M|+1)
  have ht : 0 < t := by unfold t; positivity
  have heq : b = t * (|M|+1) := (div_mul_cancel₀ b (by positivity : |M|+1 ≠ 0)).symm
  have hl : Tendsto (fun n => t⁻¹ * pairAvg (fun p => |f n p|)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((show Tendsto (fun n => pairAvg (fun p => |f n p|)) atTop (𝓝 0) from he).const_mul t⁻¹)
  filter_upwards [hM, hl.eventually (gt_mem_nhds ht)] with n hM' hn
  calc
    _ ≤ pairAvg (fun p => t⁻¹ * |f n p| + t * |f n p * g n p ^ 2|) := by
      apply pairAvg_mono
      intro p
      rw [abs_mul, abs_mul, abs_pow]
      have hey : |g n p| ≤ t⁻¹ + t * |g n p|^2 := by
        apply (mul_le_mul_iff_right₀ ht).mp
        rw [mul_add, mul_inv_cancel₀ ht.ne']
        nlinarith [sq_nonneg (t * |g n p| - 1), sq_nonneg (t * |g n p|)]
      linarith [mul_le_mul_of_nonneg_left hey (abs_nonneg (f n p))]
    _ < b := by
      rw [pairAvg_add, pairAvg_mul, pairAvg_mul]
      refine (add_lt_add_of_lt_of_le hn
        (mul_le_mul_of_nonneg_left (hM'.trans (le_abs_self M)) ht.le)).trans_le ?_
      linarith

end Virial.RandomMatching
