import Virial.RandomConnectedRouteBill
import Virial.RandomConnectedMiddle

/-!
# The exceptional-pair bound for concrete physical paths
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

open Residual
variable {n d u v : ℕ} {x y : Port n} {F : Prescription n 3}
    {B : Mask n d} {H : ℝ} {a b : Arm n}

abbrev Duo (n : ℕ) := Arm n × Arm n

def scripts (n u v : ℕ) := plans (Port n) u ×ˢ plans (Port n) v

def family (F : Prescription n 3) (W : Finset (Bool × Fin n)) (x y : Port n) (u v : ℕ) :=
  (scripts n u v).filter fun i => Legal F x y i.1 i.2 ∧
    ∀ j ∈ i.1 ++ i.2, vertex j.1 ∉ W

def code (x y : Port n) (i : Duo n) := path x y i.1 i.2

def mass (D : Port n → Law (Port n)) (x y : Port n) (i : Duo n) :=
  wt turn D x i.1 * wt turn D y i.2

def close (D : Port n → Law (Port n)) (i j : Port n) := (D i).mass j

theorem sum_fee (D : Port n → Law (Port n)) (x y : Port n) (u v : ℕ) :
    ∑ i ∈ scripts n u v, fee D x y i.1 i.2 = join turn D x y u v (close D) := by
  unfold scripts join
  rw [sum_product]
  simp only [fee,read,close,mul_sum,mul_assoc]

theorem length_pair {i : Duo n} (h : i ∈ scripts n u v) : i.1.length = u ∧ i.2.length = v :=
  ⟨mem_plans.mp (mem_product.mp h).1,mem_plans.mp (mem_product.mp h).2⟩

theorem pins_bound (p : Pairing n 3) (x y : Port n) (a b : Arm n) :
    (used p x y a b).card ≤ 2*(a.length + b.length + 1) := by
  have he (x : Port n) (a : Arm n) : (edges x a).length = a.length := by
    induction a generalizing x with
    | nil => rfl
    | cons i a ih => obtain ⟨z,c⟩ := i; simp [edges,ih]
  have hs : (sources (path x y a b)).card ≤ a.length + b.length + 1 := by
    refine le_trans (b := ((path x y a b).map Prod.fst).length) ?_ ?_
    · unfold sources; apply List.toFinset_card_le
    simp [path,bridge,he,Nat.add_assoc]
  unfold used pins
  rw [two_mul]
  exact (card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans hs) (card_image_le.trans hs))

def hazard (u v : ℕ) (H : ℝ) := ((2*(u+v+1):ℕ):ℝ) * H

theorem close_held (B : Mask n d) (p : Pairing n 3) (S : EdgeSet n 3) (i j : Port n) :
    close (held B p S) i j ≤ close (draw B) i j + flag (pins p S) i * flag (pins p S) j := by
  have h0 := (draw B i).nonneg j
  unfold close held clamp flag
  by_cases h : i ∈ pins p S
  · rw [if_pos h,if_pos h,one_mul]
    by_cases he : mate p i = j
    · have hj := (mate_pins p S i).mpr h
      rw [he] at hj
      simp [fixed,he,hj,h0]
    · simp only [fixed,if_neg he]
      exact add_nonneg h0 (by split <;> norm_num)
  · simp [h]

theorem pinned_bound (hH : 0 ≤ H) (hu : ∀ i j, (draw B i).mass j ≤ H)
    (hl : Legal F x y a b) {p : Pairing n 3} (hp : Fits (path x y a b) p) :
    let K := held B p (sources (path x y a b))
    join turn K x y a.length b.length (close K) ≤
      replay turn (draw B) x y a b (close (draw B)) +
        toll a.length b.length (hazard a.length b.length H) H := by
  let A := used p x y a b
  have hr : Rare turn (draw B) A (hazard a.length b.length H) := fun i c =>
    (port_rare B hH hu A i c).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (pins_bound p x y a b)) hH)
  obtain ⟨h0,h1⟩ := physical_prefix hl hp
  exact middle_bound (by unfold hazard; positivity) hr hH h0 h1
    (fun i j => (draw B i).nonneg j) hu (close_held B p _)

variable {W : Finset (Bool × Fin n)} {i : Duo n}

theorem sum_after_first (hH : 0 ≤ H) (hu : ∀ r s, (draw B r).mass s ≤ H)
    (hi : i ∈ family F W x y u v) :
    ∑ j ∈ family F W x y u v, Residual.price B.left B.right F (code x y i ++ code x y j) ≤
      Residual.price B.left B.right F (code x y i) *
        (2^(u+v) * (replay turn (draw B) x y i.1 i.2 (close (draw B)) +
          toll u v (hazard u v H) H)) := by
  by_cases h : realizes B.left B.right (F ++ code x y i)
  · obtain ⟨p,_,hp⟩ := h
    let K := held B p (sources (code x y i))
    have he := pinned_bound hH hu (mem_filter.mp hi).2.1 (fit_right hp)
    obtain ⟨ha,hb⟩ := length_pair (mem_filter.mp hi).1
    dsimp only at he
    rw [ha,hb] at he
    refine le_trans (b := Residual.price B.left B.right F (code x y i) *
      (2^(u+v) * ∑ j ∈ scripts n u v, fee K x y j.1 j.2)) ?_ ?_
    · rw [mul_sum,mul_sum]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (show family F W x y u v ⊆ scripts n u v from filter_subset _ _)
        (fun j _ _ => mul_nonneg (price_nn _ _ _)
          (mul_nonneg (by positivity) (fee_nn _ _ _ _ _))))
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hc,hd⟩ := length_pair (mem_filter.mp hj).1
      have ht := union_le B (mem_filter.mp hj).2.1 (fit_right hp)
      rw [hc,hd] at ht
      exact ht
    · rw [sum_fee]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity))
        (price_nn _ _ _)
  · have hz : Residual.price B.left B.right F (code x y i) = 0 := by rw [Residual.price,dif_neg h]
    rw [hz,zero_mul]
    refine sum_nonpos fun j _ => ?_
    have ht : ¬ realizes B.left B.right (F ++ (code x y i ++ code x y j)) := by
      rw [← List.append_assoc]
      exact fun ⟨p,hp,hq⟩ => h ⟨p,hp,fit_left hq⟩
    rw [Residual.price,dif_neg ht]

end Route
end Virial.RandomMatching.Connected
