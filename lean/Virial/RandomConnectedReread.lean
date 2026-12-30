import Virial.RandomConnectedRouteCover

/-!
# Conditional mass of the enlarged circuit family after one read
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

open Search
variable {n k t : ℕ} {p : Pairing n 3} {a : Prescription n 3} {A : ℝ}
variable {P : Law (Pairing n 3)} {j d : ℕ}
  {R : Finset (Port n × List Bool)} {S : Pairing n 3 → Finset (EdgeSet n 3)}

theorem res_mono {f g : Pairing n 3 → ℝ} (h : ∀ p, Fits a p → f p ≤ g p) :
    restricted P a f ≤ restricted P a g := by
  apply sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_left _ (P.nonneg p)
  by_cases hp : Fits a p
  · simpa [present,hp] using h p hp
  simp [present,hp]

theorem res_mul (P : Law (Pairing n 3)) (a : Prescription n 3) (c : ℝ)
    (f : Pairing n 3 → ℝ) :
    restricted P a (fun p => c * f p) = c * restricted P a f := by
  simp only [restricted,expectation,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem res_const (P : Law (Pairing n 3)) (a : Prescription n 3) (c : ℝ) :
    restricted P a (fun _ => c) = prob P a * c := by
  simp only [restricted,prob,present,expectation,sum_mul,mul_assoc]

theorem res_sum {ι : Type} (P : Law (Pairing n 3)) (a : Prescription n 3)
    (W : Finset ι) (f : ι → Pairing n 3 → ℝ) :
    restricted P a (fun p => ∑ i ∈ W, f i p) = ∑ i ∈ W, restricted P a (f i) := by
  simp only [restricted,expectation,mul_sum]
  rw [sum_comm]

theorem reread (hP : Blocks P A) (hn : 0 < n) (hA : 0 ≤ A)
    (hk : A*k ≤ n) (hb : 3*(a.length+j) ≤ k)
    (hr : ∀ i ∈ R, i.2.length = j)
    (hs : ∀ p, Fits a p → S p ⊆ circuits p j)
    (hd : ∀ p, Fits a p → coded p (known false a) d)
    (hu : ∀ p, Fits a p → ∀ s ∈ S p, ∃ i ∈ R, trail p i.1 i.2 = s) :
    restricted P a (fun p => (S p).card) ≤
      prob P a * (2^d + R.card * ((j:ℝ)*(A*k/n))) := by
  calc
    _ ≤ restricted P a (fun p => 2^d + ∑ i ∈ R, readsAt p a 1 i) := by
      refine res_mono fun p hp => total_le (a := a) (t := 0) ?_ (hs p hp) hp (hd p hp)
      intro s h
      obtain ⟨i,hi,he⟩ := hu p hp s h
      exact ⟨i,hi,he,Nat.zero_le _⟩
    _ = prob P a * 2^d + ∑ i ∈ R, restricted P a (fun p => readsAt p a 1 i) := by
      rw [← res_const,← res_sum]
      simp only [restricted,expectation,mul_add,sum_add_distrib]
    _ ≤ prob P a * 2^d + ∑ _i ∈ R, prob P a * ((j:ℝ)*(A*k/n)) := by
      apply add_le_add_right
      refine sum_le_sum fun i hi => ?_
      have he := hr i hi
      have hx := hits_tail hP hA hn hk i.2 i.1 (a := a) (by rwa [he]) 1
      simpa only [he,pow_one,readsAt] using hx
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

end Window
end Virial.RandomMatching.Connected
