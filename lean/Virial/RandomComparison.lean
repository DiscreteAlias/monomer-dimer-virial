import Virial.RandomBaseline
import Virial.RandomCounts
import Virial.RandomNewton
import Virial.RandomUniform

/-!
All the comparisons hold on one event. The assumptions concern the size of
the logarithmic residual, never the signs of the differences being tested.
-/

noncomputable section
open Filter Topology
namespace Virial.RandomMatching

/-- Relative error strictly below ε, even at the final matching size. -/
def CloseTo (n : ℕ) (ε : ℝ) (f g : ℕ → ℝ) : Prop :=
  ∀ i k : ℕ, 2 ≤ k → i+k ≤ n →
    |diff k f i - diff k g i| < ε * diff k g i

def BothClose (n r : ℕ) (ε : ℝ) (m : ℕ → ℝ) : Prop :=
  CloseTo n ε (graphSeq n r m) (dRef n r) ∧ CloseTo n ε (virialSeq m) (uRef n r)

/-- III.5 and IV.5, with strict signs at orders two and higher. -/
def BothPositive (n r : ℕ) (m : ℕ → ℝ) : Prop :=
  (∀ i k, i+k ≤ n → 0 ≤ diff k (graphSeq n r m) i) ∧
  (∀ i k, 2 ≤ k → i+k ≤ n →
     0 < diff k (graphSeq n r m) i ∧ 0 < diff k (virialSeq m) i)

theorem bothClose_of_bound {R M ε : ℝ} (hR : 1 < R) (hM : 0 ≤ M)
    (he : 0 < ε) {r : ℕ} (hr : 2 ≤ r) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ → ℝ, (∀ j, j ≤ n → 0 < m j) →
      wt n R (residual n r m) ≤ M → BothClose n r ε m := by
  filter_upwards [uniform_triangle hR hM he hr] with n hn
  intro m hm hw
  have hR' : 0 < R := zero_lt_one.trans hR
  have hR1 : 0 < R - 1 := sub_pos.mpr hR
  have h {i k : ℕ} (hk : 2 ≤ k) (hik : i+k ≤ n)
      (f : ℕ → ℝ) (hf : f = dRef n r ∨ f = uRef n r) :
      |diff k (residual n r m) i| < ε * diff k f i := by
    obtain ⟨h₁, h₂⟩ := ref_lower hr hk hik f hf
    refine hn i k hk hik _ _ ?_ ?_ h₁ h₂
    · refine (wt_low_sharp hR hik _).trans ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity)
    · exact (wt_high hR hik _).trans (div_le_div_of_nonneg_right hw (by positivity))
  have hr' : 0 < r := by omega
  constructor
  · intro i k hk hik
    rw [diff_graphSeq hr' hm hk hik, add_sub_cancel_left]
    exact h hk hik _ (Or.inl rfl)
  · intro i k hk hik
    rw [diff_virialSeq hr' hm hk hik, sub_right_comm, sub_self, zero_sub, abs_neg]
    exact h hk hik _ (Or.inr rfl)

theorem CloseTo.strict {n : ℕ} {f g : ℕ → ℝ} (h : CloseTo n 1 f g)
    {i k : ℕ} (hk : 2 ≤ k) (hik : i+k ≤ n) : 0 < diff k f i := by
  have hd := (abs_lt.mp (h i k hk hik)).1
  linarith

theorem BothClose.positive {n r : ℕ} {m : ℕ → ℝ} (h : BothClose n r 1 m)
    (hn : 0 < n) (hr : 0 < r) (h0 : m 0 = 1) (h1 : m 1 = (r : ℝ) * n) :
    BothPositive n r m := by
  exact ⟨graph_lower_orders (graphSeq_zero n r h0) (graphSeq_one hn hr h1)
    (fun _ _ hk hik => h.1.strict hk hik),
    fun _ _ hk hik => ⟨h.1.strict hk hik, h.2.strict hk hik⟩⟩

end Virial.RandomMatching
