import Virial.RandomLiftWindow

/-! From one-dimensional expectations to spectral inference. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation Bass

variable {r : ℕ} {l : Filter ℕ} {A : ℝ} {law : (n : ℕ) → Law (Pairing n r)}

def MeansFit (law : (n : ℕ) → Law (Pairing n r)) (μ : Means) (l : Filter ℕ) :=
  ∃ c : ℝ, 0 < c ∧ ∃ δ : ℕ → ℝ, Tendsto δ l (𝓝 0) ∧
    ∀ᶠ n in l, ∀ m : ℕ, 2*(m:ℝ) ≤ c*Real.log n →
      ∑ i : Fin m, |μ.rate i - (exactRates (law n)).rate i| ≤ δ n

theorem cover_of_means {μ : Means} (hl : l ≤ atTop) (hA : 0 ≤ A)
    (hp : ∀ᶠ n in l, Blocks (law n) A ∧ simple (law n))
    (hf : MeansFit law μ l) : CoverInput law μ l := by
  obtain ⟨c,hc,δ,hδ,hfit⟩ := hf
  refine ⟨⟨A,hA,hp.mono fun _ h => h.1⟩,min c (radius r A),lt_min hc (radius_pos r hA),
    fun n => 2 * δ n + slack n,?_,?_⟩
  · simpa using (hδ.const_mul 2).add (slack_zero.mono_left hl)
  have hn : ∀ᶠ n : ℕ in l, envelope r A ^ 42 ≤ (n:ℝ) :=
    (tendsto_natCast_atTop.mono_left hl).eventually (eventually_ge_atTop _)
  filter_upwards [hp,hn,hfit,(eventually_ge_atTop 1).filter_mono hl] with n h he ht hn'
  intro m hm
  have hlog := Real.log_nonneg (by exact_mod_cast hn' : (1:ℝ) ≤ n)
  have h₁ := ht m (hm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hlog))
  have h₂ := hm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hlog)
  obtain ⟨b,hb⟩ := window_budget hA rfl he h₂
  obtain ⟨hs,hq⟩ := finite_clean_poisson b hA h.1 h.2 μ
  have hd : drift (law n) μ m ≤ δ n := by
    simp only [exact_rate h.1] at h₁
    exact h₁
  have hz : 0 ≤ δ n := le_trans (sum_nonneg fun _ _ => abs_nonneg _) hd
  refine ⟨hs.trans (hb.trans (le_add_of_nonneg_left (by positivity))),?_⟩
  exact fun E => (hq E).trans (add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num)) hb)


theorem recover_from_means {k : ℕ → ℕ} (hd : 3 ≤ r) (hl : l ≤ atTop)
    (F : ℕ → Base r) (h : ℕ) (hg : Tendsto k l atTop)
    (hk : Tendsto (fun n => (k n:ℝ)/n) l (𝓝 0)) (hA : 0 ≤ A)
    (hp : ∀ᶠ n in l, Blocks (law n) A ∧ simple (law n)) (hf : MeansFit law (model hd (F h)) l) :
    Tendsto (fun n => error (fun i => (F i).characteristic) (fun i => model hd (F i))
      (range (n+1)) h (law n) (k n) (depth n r (k n)) (fun p => observation p (k n))) l (𝓝 0) :=
  recover_polynomial hd hl F h hg hk (cover_of_means hl hA hp hf)

end Virial.RandomMatching.Inverse.Lift
