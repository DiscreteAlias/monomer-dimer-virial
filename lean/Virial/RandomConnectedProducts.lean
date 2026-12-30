import Virial.RandomConnectedReadings
import Virial.RandomNoiseWeight

/-!
# A relative sampling estimate for residual extensions

For two partially overlapping readings take the union of the extra
sources before applying the theorem. There is one replacement factor
per distinct fresh source, including through any common prefixes.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}

namespace Residual
variable {d k : ℕ} {u v : Stub n r → Fin d} {s t : EdgeSet n r} {w : ℝ}

/-- Keep a joint mass unnormalized so feasibility need not be tested
again after every division. -/
theorem product_bound (hA : 0 ≤ A) (hn : 0 < n)
    (hw : ∀ p, P.mass p = if ∀ x, v (p x) = u x then w else 0)
    (hv : Noise.large v A) (p : Pairing n r) (hp : ∀ x, v (p x) = u x)
    (hk : (s ∪ t).card ≤ k) (ha : A*k ≤ (n:ℝ)) (hf : k*(A/n*k) ≤ (1:ℝ)/2)
    (hd : Disjoint s t) :
    (1 - k*(A/n*k)) * (Lift.weight P p s * Noise.independent u v p t) ≤
      Lift.weight P p (s ∪ t) ∧
    Lift.weight P p (s ∪ t) ≤
      (1 + 2*(k*(A/n*k))) * (Lift.weight P p s * Noise.independent u v p t) := by
  let δ := k*(A/n*k)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hf' : δ ≤ 1 := hf.trans (by norm_num)
  have h (a : EdgeSet n r) (ha' : a.card ≤ k) :
      (1-δ) * Lift.weight P p a ≤ Noise.independent u v p a ∧
        Noise.independent u v p a ≤ Lift.weight P p a := by
    obtain ⟨hl,hr⟩ := Noise.product_weight hA hn hw hv p hp ha' ha hf'
    refine ⟨le_trans ?_ hl,hr⟩
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha') (by positivity : 0 ≤ A/n*k)) 1)
        (Lift.nonneg _ _)
  have hs := h s ((card_le_card subset_union_left).trans hk)
  have hu := h (s ∪ t) hk
  have ht : 0 ≤ Noise.independent u v p t :=
    prod_nonneg fun x _ => (Noise.edge_small u hv hA hn x _).1
  have H : Noise.independent u v p (s ∪ t) =
      Noise.independent u v p s * Noise.independent u v p t := prod_union hd
  rw [H] at hu
  constructor
  · rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hs.1 ht).trans hu.2
  · have hu' := hu.1.trans (mul_le_mul_of_nonneg_right hs.2 ht)
    have hmul := mul_le_mul_of_nonneg_left hu' (show 0 ≤ 1 + 2*δ by positivity)
    refine le_trans ?_ hmul
    rw [← mul_assoc]
    have h1 : δ ≤ 1/2 := hf
    exact le_mul_of_one_le_left (Lift.nonneg _ _) (by nlinarith)

/-- Represent an arbitrary consistent extension by a set difference.
Pair repetitions, including a repeated whole reading, cost nothing. -/
theorem joint_word (P : Law (Pairing n r)) (p : Pairing n r) (s t : EdgeSet n r) :
    prob P (word p s ++ word p t) = Lift.weight P p (s ∪ (t \ s)) := by
  have h (q : Pairing n r) :
      Fits (word p s ++ word p t) q ↔ Fits (word p (s ∪ (t \ s))) q := by
    have hu : s ∪ (t \ s) = s ∪ t := by ext; simp
    rw [hu,word_fits_iff]
    have hv : Fits (word p s ++ word p t) q ↔ Fits (word p s) q ∧ Fits (word p t) q := by
      constructor
      · exact fun h => ⟨fun e he => h e (List.mem_append.mpr (Or.inl he)),
          fun e he => h e (List.mem_append.mpr (Or.inr he))⟩
      · intro h e he
        exact (List.mem_append.mp he).elim (h.1 e) (h.2 e)
    rw [hv,word_fits_iff,word_fits_iff]
    simp only [mem_union]
    exact ⟨fun hh a ha => ha.elim (hh.1 a) (hh.2 a),
      fun hh => ⟨fun a ha => hh a (.inl ha),fun a ha => hh a (.inr ha)⟩⟩
  unfold Lift.weight prob expectation
  refine sum_congr rfl fun q _ => ?_
  simp only [h]

end Residual

end Virial.RandomMatching.Connected
