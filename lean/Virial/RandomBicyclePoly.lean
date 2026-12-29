import Virial.RandomBicycleLimit

noncomputable section
namespace Virial.RandomMatching.Bicycle.Explore

def Poly (f : ℕ → ℝ) := ∃ M : ℝ, ∃ k : ℕ, 0 ≤ M ∧
  ∀ t : ℕ, 0 ≤ f t ∧ f t ≤ M * ((t:ℝ)+1)^k

variable {f g : ℕ → ℝ}

theorem Poly.const {c : ℝ} (hc : 0 ≤ c) : Poly (fun _ => c) :=
  ⟨c,0,hc,fun _ => ⟨hc,by simp⟩⟩

theorem Poly.id : Poly (fun t => (t:ℝ)) :=
  ⟨1,1,zero_le_one,fun t => ⟨by positivity,by simp⟩⟩

theorem Poly.add (hf : Poly f) (hg : Poly g) : Poly (fun t => f t + g t) := by
  obtain ⟨M,k,hm,he⟩ := hf
  obtain ⟨B,j,hb,hd⟩ := hg
  refine ⟨M+B,k+j,by positivity,fun t => ⟨add_nonneg (he t).1 (hd t).1,?_⟩⟩
  rw [add_mul]
  exact add_le_add ((he t).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by simp) (by omega)) hm)) ((hd t).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by simp) (by omega)) hb))

theorem Poly.mul (hf : Poly f) (hg : Poly g) : Poly (fun t => f t * g t) := by
  obtain ⟨M,k,hm,he⟩ := hf
  obtain ⟨B,j,hb,hd⟩ := hg
  refine ⟨M*B,k+j,by positivity,fun t => ⟨mul_nonneg (he t).1 (hd t).1,?_⟩⟩
  rw [pow_add,mul_mul_mul_comm]
  exact mul_le_mul (he t).2 (hd t).2 (hd t).1 (by positivity)

theorem Poly.pow (hf : Poly f) (j : ℕ) : Poly (fun t => f t ^ j) := by
  obtain ⟨M,k,hm,he⟩ := hf
  refine ⟨M^j,k*j,by positivity,fun t => ⟨pow_nonneg (he t).1 _,?_⟩⟩
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (he t).1 (he t).2 _

theorem Poly.nonneg (hf : Poly f) (t : ℕ) : 0 ≤ f t := by
  obtain ⟨_,_,_,h⟩ := hf
  exact (h t).1

end Virial.RandomMatching.Bicycle.Explore
