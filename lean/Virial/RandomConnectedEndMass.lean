import Virial.RandomConnectedExcursions

/-!
# A second conditional estimate after a route has been read
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

open Search
variable {n k t : ℕ} {p : Pairing n 3} {a : Prescription n 3} {A : ℝ}

variable {P : Law (Pairing n 3)} {z y : Pairing n 3 → ℝ}

theorem nested (p : Pairing n 3) (a : Prescription n 3) (x : Port n) (r : List Bool)
    {q : Pairing n 3} (h : Fits (endList p a x r) q) : Fits a q := by
  induction r generalizing x a with
  | nil => exact h
  | cons c r ih =>
    rw [endList] at h
    dsimp only at h
    have hb := ih (a := _) (x := _) h
    unfold record at hb
    split at hb
    · exact hb
    exact ((extend_fits ..).mp hb).2

theorem known_extension (b : Bool) (x : Stub n 3) (v : Stub n 3)
    (hx : x ∈ known b a) (hp : Fits (extend b x v a) p) :
    ∀ q, Fits (extend b x v a) q ↔ Fits a q := by
  intro q
  rw [extend_fits]
  obtain ⟨he,ha⟩ := (extend_fits ..).mp hp
  exact ⟨And.right,fun h => ⟨(exposed_eq hx h ha).trans he,h⟩⟩

theorem ending (ha : Fits a p) (x : Port n) (r : List Bool)
    {q : Pairing n 3} (h : Fits (endList p a x r) q) :
    hits q a x r = hits p a x r := by
  induction r generalizing x a with
  | nil => rfl
  | cons c r ih =>
    rw [endList] at h
    dsimp only at h
    have hb := nested _ _ _ _ h
    have he : look x.1 q x.2 = look x.1 p x.2 := by
      unfold record at hb
      split at hb
      · next hx => exact exposed_eq hx hb ha
      exact ((extend_fits ..).mp hb).1
    rw [hits,hits]
    dsimp only
    rw [he]
    congr 1
    refine ih (a := _) ?_ _ h
    unfold record
    split
    · exact ha
    exact (extend_fits ..).mpr ⟨rfl,ha⟩

theorem end_compare (x : Port n) (r : List Bool)
    (h : ∀ p, Fits a p →
      restricted P (endList p a x r) z ≤ restricted P (endList p a x r) y) :
    restricted P a z ≤ restricted P a y := by
  induction r generalizing x a with
  | nil =>
    by_cases ha : ∃ p, Fits a p
    · obtain ⟨p,hp⟩ := ha
      exact h p hp
    push_neg at ha
    simp [restricted,expectation,present,ha]
  | cons c r ih =>
    rw [split_query P a x.1 x.2 z,split_query P a x.1 x.2 y]
    refine sum_le_sum fun v _ => ?_
    let b := extend x.1 x.2 v a
    by_cases hh : ∃ p, Fits b p
    · obtain ⟨p,hp⟩ := hh
      by_cases hx : x.2 ∈ known x.1 a
      · have he := known_extension x.1 x.2 v hx hp
        have hw (f : Pairing n 3 → ℝ) :
            restricted P b f = restricted P a f := by
          simp only [restricted,expectation,present,b,he]
        refine (hw z).le.trans (le_trans ?_ (hw y).ge)
        refine ih (advance x v c) (fun q hq => ?_)
        have hv := (exposed_eq hx hq ((extend_fits ..).mp hp).2).trans ((extend_fits ..).mp hp).1
        simpa [endList,record,hx,hv] using h q hq
      refine ih (advance x v c) (fun q hq => ?_)
      obtain ⟨he,hq⟩ := (extend_fits ..).mp hq
      simpa [endList,record,hx,he] using h q hq
    push_neg at hh
    change restricted P b z ≤ restricted P b y
    simp [restricted,expectation,present,hh]

end Window
end Virial.RandomMatching.Connected
