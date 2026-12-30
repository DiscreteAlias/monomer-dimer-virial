import Virial.RandomConnectedRouteProduct

/-!
# Charging the second path after freezing the first

The Residual.price of a union factors at the frozen first path. The clamped
kernel is independent of the chosen completion of the first word.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

open Residual
variable {n d : ℕ} {x y : Port n} {a b : Arm n}
    {p q : Pairing n 3} {F U V : Prescription n 3} {B : Mask n d}

theorem fit_left (h : Fits (U ++ V) p) : Fits U p :=
  fun _ he => h _ (List.mem_append.mpr (.inl he))

theorem fit_right (h : Fits (U ++ V) p) : Fits V p :=
  fun _ he => h _ (List.mem_append.mpr (.inr he))

theorem price_split (ht : ∀ i, B.right (p i) = B.left i) (hp : Fits (F ++ (U ++ V)) p) :
    Residual.price B.left B.right F (U ++ V) =
    Residual.price B.left B.right F U *
      Noise.independent B.left B.right p (sources V \ (sources F ∪ sources U)) := by
  have hp' := hp
  rw [← List.append_assoc] at hp'
  rw [price_eq hp ht,price_eq (fit_left hp') ht,sources_append]
  have he : (sources U ∪ sources V) \ sources F =
      (sources U \ sources F) ∪ (sources V \ (sources F ∪ sources U)) := by
    ext i
    simp
    tauto
  have hd : Disjoint (sources U \ sources F) (sources V \ (sources F ∪ sources U)) :=
    disjoint_left.mpr fun i hi hi' =>
      (mem_sdiff.mp hi').2 (mem_union_right _ (mem_sdiff.mp hi).1)
  rw [he]
  exact prod_union hd

theorem agree_held (B : Mask n d) (hp : Fits U p) (hq : Fits U q) :
    held B p (sources U) = held B q (sources U) := by
  have he (i : Stub n 3) (hi : i ∈ sources U) : p i = q i := by
    obtain ⟨e,he,rfl⟩ := mem_sources.mp hi
    exact (hp e he).trans (hq e he).symm
  have ha : pins p (sources U) = pins q (sources U) := by
    unfold pins
    have ht : (sources U).image (fun i => (true,p i)) =
        (sources U).image (fun i => (true,q i)) := by
      apply image_congr
      intro i hi
      dsimp only
      rw [he i hi]
    rw [ht]
  funext x
  unfold held clamp
  rw [ha]
  split
  · next hx =>
    rcases mem_union.mp hx with hx|hx <;> obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    · simp [mate,he i hi]
    · change fixed (false,p.symm (q i)) = fixed (false,q.symm (q i))
      rw [q.symm_apply_apply,← he i hi,p.symm_apply_apply]
  · rfl

theorem fee_nn (D : Port n → Law (Port n)) (x y : Port n) (a b : Arm n) :
    0 ≤ fee D x y a b :=
  mul_nonneg (mul_nonneg (wt_nn _ _ _ _) (wt_nn _ _ _ _)) ((D _).nonneg _)

/-- Exact Residual.price for a compatible second path, including the entire diagonal. -/
theorem union_fee (hl : Legal F x y a b) (hq : Fits U q)
    (ht : ∀ i, B.right (p i) = B.left i) (hp : Fits (F ++ (U ++ path x y a b)) p) :
    Residual.price B.left B.right F (U ++ path x y a b) =
      Residual.price B.left B.right F U *
        ((2:ℝ)^(a.length+b.length) * fee (held B q (sources U)) x y a b) := by
  rw [price_split ht hp,← all_charges,← agree_held B (fit_left (fit_right hp)) hq,
    charged_sources B (sources U) _ hl.sides (fit_right (fit_right hp)) hl.unique]
  have he : sources (path x y a b) \ (sources F ∪ sources U) =
      sources (path x y a b) \ sources U := by
    ext i
    simp only [mem_sdiff,mem_union]
    have hi : i ∈ sources (path x y a b) → i ∉ sources F :=
      fun h => disjoint_left.mp hl.fresh h
    tauto
  rw [he]
  rfl

theorem price_nn (B : Mask n d) (F U : Prescription n 3) :
    0 ≤ Residual.price B.left B.right F U := by
  unfold Residual.price
  split
  · refine prod_nonneg fun i _ => ?_
    unfold Noise.edge Noise.pop
    split <;> positivity
  · exact le_rfl

theorem union_le (B : Mask n d) (hl : Legal F x y a b) (hq : Fits U q) :
    Residual.price B.left B.right F (U ++ path x y a b) ≤
      Residual.price B.left B.right F U *
        ((2:ℝ)^(a.length+b.length) * fee (held B q (sources U)) x y a b) := by
  by_cases h : realizes B.left B.right (F ++ (U ++ path x y a b))
  · obtain ⟨p,ht,hp⟩ := h
    exact (union_fee hl hq ht hp).le
  · rw [Residual.price,dif_neg h]
    exact mul_nonneg (price_nn _ _ _) (mul_nonneg (by positivity) (fee_nn _ _ _ _ _))

end Route
end Virial.RandomMatching.Connected
