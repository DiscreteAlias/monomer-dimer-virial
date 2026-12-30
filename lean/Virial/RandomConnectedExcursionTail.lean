import Virial.RandomConnectedExcursions

/-!
# A traversal makes at least t fresh returns with probability bounded by a power
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

open Search
variable {n k t : ℕ} {p : Pairing n 3} {a : Prescription n 3} {A : ℝ}

theorem widen {z : Pairing n 3 → ℝ} {d : ℕ} (h : Script A k z a d t) :
    Script A k z a (d+1) t := by
  induction h with
  | stop h => exact Script.stop h
  | ask b x W hx hs hw _ ih => exact Script.ask b x W hx hs hw ih

theorem hits_script (hA : 0 ≤ A) (hk : A*k ≤ n)
    (l : List Bool) (x : Port n) (hb : 3*(a.length+l.length) ≤ k)
    (z : Pairing n 3 → ℝ)
    (hz : ∀ p, Fits a p → z p ≤ if t ≤ hits p a x l then 1 else 0) :
    Script A k z a l.length t := by
  induction l generalizing a x t with
  | nil =>
    apply Script.stop
    intro p hp
    simpa [hits] using hz p hp
  | cons c l ih =>
    cases t with
    | zero => exact Script.stop (by intro p hp; simpa using hz p hp)
    | succ t =>
      rw [List.length_cons] at hb ⊢
      have hlen (y) : 3*((Search.extend x.1 x.2 y a).length + l.length) ≤ k := by
        simp only [Search.extend,List.length_cons]
        omega
      by_cases hx : x.2 ∈ known x.1 a
      · by_cases hp : ∃ p, Fits a p
        · obtain ⟨p,hp⟩ := hp
          let y := look x.1 p x.2
          refine widen (ih (a := a) (t := t+1) (advance x y c) (by omega) ?_)
          intro q hq
          have he : look x.1 q x.2 = y := exposed_eq hx hq hp
          have he' := hz q hq
          simpa [hits,he,feeHit,hx,record] using he'
        exact Script.stop (fun p hf => False.elim (hp ⟨p,hf⟩))
      have hc := known_card x.1 a
      refine Script.ask x.1 x.2 (marked a x.1) hx
        ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega : (known x.1 a).card ≤ k)) hA).trans hk)
        ((marked_card x.1 a).trans (by omega)) ?_
      intro y
      refine ih (advance x y c) (hlen y) ?_
      intro q hq
      obtain ⟨he,hq'⟩ := (extend_fits ..).mp hq
      have hh := hz q hq'
      by_cases hy : y ∈ marked a x.1
      · simpa [hits,he,feeHit,record,hx,hy,Nat.one_add] using hh
      simpa [hits,he,feeHit,record,hx,hy] using hh


theorem hits_tail {P : Law (Pairing n 3)} (hP : Blocks P A)
    (hA : 0 ≤ A) (hn : 0 < n) (hk : A*k ≤ n)
    (l : List Bool) (x : Port n) (hb : 3*(a.length+l.length) ≤ k) (t : ℕ) :
    restricted P a (fun p => if t ≤ hits p a x l then 1 else 0) ≤
      prob P a * ((l.length:ℝ)*(A*k/n))^t :=
  script_mass hP hn hA (hits_script hA hk l x hb _ (fun _ _ => le_rfl))

end Window
end Virial.RandomMatching.Connected
