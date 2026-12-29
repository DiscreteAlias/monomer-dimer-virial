import Virial.RandomBicycleDecay

/-! From the centred two-step recurrence to the path hypothesis of the
finite-difference argument. Both positive parities are needed. -/
noncomputable section
namespace Virial.RandomMatching.Bicycle.Slot

def normalized (K U : Seq) (r : ℕ) : Prop :=
  ∃ s : Seq, (∀ i, |s i| ≤ 64^i) ∧ (∀ i, stencil s i = 0) ∧
    ∀ i, K (2*i+r) - U (2*i+r) = 8^(r-1) * (49/50)^(2*i+r) * s i

theorem parity_bound {K U : Seq} {r : ℕ} (hr : r = 1 ∨ r = 2)
    (h : normalized K U r) (i : ℕ) :
    |K (2*i+r) - U (2*i+r)| ≤ 65544 * rate^(2*i+r) := by
  obtain ⟨s,hs,hst,he⟩ := h
  rw [he,abs_mul,abs_of_nonneg (by positivity :
    (0:ℝ) ≤ 8^(r-1) * (49/50)^(2*i+r))]
  refine (mul_le_mul_of_nonneg_left (centred_bound s hs hst i) (by positivity)).trans ?_
  have hr' : (8:ℝ)^(r-1) ≤ 8 := by rcases hr with rfl|rfl <;> norm_num
  have hb : 1 ≤ root^r := one_le_pow₀ (by linarith [root_bounds.1])
  have hp : 0 < root := by linarith [root_bounds.1]
  have hc : (8:ℝ)^(r-1) * 8193 ≤ 65544 * root^r := by linarith
  unfold rate b
  rw [mul_pow,pow_add root,pow_mul root]
  linarith only [mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ (49/50:ℝ)^(2*i+r)*(root^2)^i)]

theorem path_bound (K U : Seq) (hz : K 0 = 0) (hz' : U 0 = 0)
    (hk : ∀ i, |K i| ≤ 8^i) (hu : ∀ i, U (i+3) = 64 * U (i+1))
    (ho : normalized K U 1) (he : normalized K U 2) :
    PathBound rate 65544 K := by
  refine ⟨by norm_num,hz,fun i => (hk i).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num)),U,hu,?_⟩
  intro n
  by_cases hn : n = 0
  · simp [hn,hz,hz']
    <;> norm_num
  obtain ⟨i,rfl|rfl⟩ : ∃ i, n = 2*i+1 ∨ n = 2*i+2 := ⟨(n-1)/2,by omega⟩
  · exact parity_bound (Or.inl rfl) ho i
  · exact parity_bound (Or.inr rfl) he i

end Virial.RandomMatching.Bicycle.Slot
