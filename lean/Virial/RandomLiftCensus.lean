import Virial.RandomLiftUniform
import Virial.RandomLiftWalks
import Mathlib.Data.Fintype.CardEmbedding

/-! First-moment computation with a deterministic rooted-word census.
All-distinct sheet labels suffice for the lower bound. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation Stein Forcing

variable {n r N k D : ℕ} {P : Law (Pairing n r)} {u v : Stub n r → Fin D}
  {W : Type} {T : Finset W}

structure Census (u v : Stub n r → Fin D) (N k : ℕ) (T : Finset W) where
  sheets : W → Finset (Fin k → Fin N)
  distinct : ∀ a ∈ T, ∀ z, Function.Injective z → z ∈ sheets a
  mask : W → (Fin k → Fin N) → EdgeSet n r
  perm : W → (Fin k → Fin N) → Pairing n r
  card : ∀ a ∈ T, ∀ z ∈ sheets a, (mask a z).card = k
  typed : ∀ a ∈ T, ∀ z ∈ sheets a, ∀ x, v (perm a z x) = u x
  count : ∀ p : Pairing n r, (∀ x, v (p x) = u x) → 2 * k * circuitCount p k =
    ∑ a ∈ T, ∑ z ∈ sheets a, if Fits (word (perm a z) (mask a z)) p then (1:ℝ) else 0

namespace Census

variable (C : Census u v N k T)

theorem sheets_card (a : W) (ha : a ∈ T) :
    (N-k)^k ≤ (C.sheets a).card ∧ (C.sheets a).card ≤ N^k := by
  constructor
  · have hi : Fintype.card (Fin k ↪ Fin N) ≤ (C.sheets a).card := by
      rw [← card_univ]
      exact card_le_card_of_injOn (fun e : Fin k ↪ Fin N => (e : Fin k → Fin N))
        (fun e _ => C.distinct a ha e e.injective) (fun _ _ _ _ h => Function.Embedding.ext (congrFun h))
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin] at hi
    exact (Nat.pow_le_pow_left (by omega : N-k ≤ N+1-k) k).trans ((Nat.pow_sub_le_descFactorial N k).trans hi)
  · simpa only [Fintype.card_fun,Fintype.card_fin] using card_le_univ (C.sheets a)

theorem expected (h : Uniform P u v N) :
    2 * k * expectation P (fun p => circuitCount p k) =
    ∑ a ∈ T, ∑ z ∈ C.sheets a, weight P (C.perm a z) (C.mask a z) := by
  have he (p : Pairing n r) : (2*k) * (P.mass p * circuitCount p k) =
      ∑ a ∈ T, ∑ z ∈ C.sheets a, P.mass p *
        (if Fits (word (C.perm a z) (C.mask a z)) p then (1:ℝ) else 0) := by
    rw [mul_left_comm]
    by_cases hp : P.mass p = 0
    · simp [hp]
    rw [C.count p (h.support hp)]
    simp only [mul_sum]
  rw [expectation,mul_sum,sum_congr rfl (fun p _ => he p),sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm


include C in
theorem sandwich (h : Uniform P u v N) (hn : k ≤ N) :
    ((N:ℝ)-k)^k * (T.card:ℝ) ≤ (N:ℝ)^k * (2 * k * expectation P (fun p => circuitCount p k)) ∧
    ((N:ℝ)-k)^k * (2 * k * expectation P (fun p => circuitCount p k)) ≤ (N:ℝ)^k * (T.card:ℝ) := by
  rw [C.expected h]
  have hh (a) (ha : a ∈ T) (z) (hz : z ∈ C.sheets a) :
      ((N:ℝ)-k)^k * weight P (C.perm a z) (C.mask a z) ≤ 1 ∧
      1 ≤ (N:ℝ)^k * weight P (C.perm a z) (C.mask a z) := by
    simpa only [C.card a ha z hz] using h.bounds _ (C.typed a ha z hz) _ (C.card a ha z hz).le hn
  constructor
  · rw [mul_comm,← nsmul_eq_mul,← sum_const,mul_sum]
    refine sum_le_sum fun a ha => ?_
    rw [mul_sum]
    have ht : ((N:ℝ)-k)^k ≤ (C.sheets a).card := by
      rw [← Nat.cast_sub hn]
      exact_mod_cast (C.sheets_card a ha).1
    exact ht.trans (by simpa using sum_le_sum fun z hz => (hh a ha z hz).2)
  · rw [mul_comm ((N:ℝ)^k),← nsmul_eq_mul,← sum_const,mul_sum]
    refine sum_le_sum fun a ha => ?_
    rw [mul_sum]
    have ht : ((C.sheets a).card:ℝ) ≤ (N:ℝ)^k := by exact_mod_cast (C.sheets_card a ha).2
    exact le_trans (by simpa using sum_le_sum fun z hz => (hh a ha z hz).1) ht

end Census
end Virial.RandomMatching.Inverse.Lift
