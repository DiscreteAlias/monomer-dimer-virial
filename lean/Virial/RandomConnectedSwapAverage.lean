import Virial.RandomConnectedSwapCost

/-!
# Average the new target over all unused slots of its class
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}
  {s t : EdgeSet n r} {x y : Stub n r} {p q : Pairing n r}

variable {D : ℕ} {u v : Stub n r → Fin D} {w : ℝ}

def spare (u : Stub n r → Fin D) (s : EdgeSet n r) (x : Stub n r) :=
  (univ.filter fun y => u y = u x) \ s

def impact (f : Pairing n r → ℝ) (x y : Stub n r) (p : Pairing n r) :=
  (f ((Equiv.swap x y).trans p) - f p)^2

variable (hw : ∀ p, P.mass p = if ∀ i, v (p i) = u i then w else 0)
include hw

theorem has_type (hp : 0 < P.mass p) : p ∈ types u v := by
  rw [typed]
  by_contra h
  rw [hw,if_neg h] at hp
  exact lt_irrefl _ hp

theorem change_target (hx : x ∉ s) (hy : y ∈ spare u s x)
    (f : Pairing n r → ℝ) :
    expectation P (fun p => expectation P (fun q => stepCost f x (p x) (reset p s q))) =
    expectation P (fun p => expectation P (fun q => stepCost f x (p y) (reset p s q))) := by
  let τ := Equiv.swap x y
  have hxy := (mem_filter.mp (mem_sdiff.mp hy).1).2
  have hu (z) : u (τ z) = u z := by
    unfold τ
    by_cases h : z = x
    · rw [h,Equiv.swap_apply_left,hxy]
    by_cases g : z = y
    · rw [g,Equiv.swap_apply_right,hxy]
    rw [Equiv.swap_apply_of_ne_of_ne h g]
  have hp (p : Pairing n r) : P.mass (Noise.pre τ p) = P.mass p := by
    rw [hw,hw]
    have he : (∀ i, v (Noise.pre τ p i) = u i) ↔ ∀ i, v (p i) = u i := by
      change (∀ i, v (p (τ i)) = u i) ↔ _
      constructor
      · intro hh i
        obtain ⟨z,rfl⟩ := τ.surjective i
        exact (hh z).trans (hu z).symm
      exact fun hh z => (hh _).trans (hu z)
    rw [if_congr he rfl rfl]
  unfold expectation
  rw [← Equiv.sum_comp (Noise.pre τ)]
  refine sum_congr rfl fun p _ => ?_
  have hs : word (Noise.pre τ p) s = word p s := by
    symm
    apply word_eq_of_fits
    rw [word_fits_iff]
    intro z hz
    change p (Equiv.swap x y z) = _
    rw [Equiv.swap_apply_of_ne_of_ne (fun e : z = x => hx (e ▸ hz)) (fun e : z = y => (mem_sdiff.mp hy).2 (e ▸ hz))]
  have h3 : Noise.pre τ p x = p y := congrArg p (Equiv.swap_apply_left _ _)
  simp only [hp,reset,hs,h3]

theorem reindex_targets (s : EdgeSet n r) (x : Stub n r)
    (f : Pairing n r → ℝ) (hp : 0 < P.mass p) (hq : 0 < P.mass q) :
    (∑ z ∈ spare u s x, stepCost f x (p z) (reset p s q)) ≤
      ∑ z ∈ spare u s x, impact f x z (reset p s q) := by
  let G := reset p s q
  let φ := p.trans G.symm
  have ht := has_type hw hp
  have hg : G ∈ types u v := force_typed ht (word_self p s) (has_type hw hq)
  have he (z) : G (φ z) = p z := G.apply_symm_apply _
  have hs : (spare u s x).image φ ⊆ spare u s x := by
    intro e hm
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [← typed.mp hg,he,typed.mp ht,(mem_filter.mp hz).2]
    intro hh
    have hf : Fits (word p s) G := force_fits _ (consistent_of_fits (word_self p s)) q
    have hw := (word_fits_iff p G s).mp hf _ hh
    have hz' : z = φ z := p.injective ((he z).symm.trans hw)
    exact hn (hz'.symm ▸ hh)
  refine le_trans (b := ∑ z ∈ (spare u s x).image φ, impact f x z G) ?_
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
  rw [sum_image φ.injective.injOn]
  exact le_rfl

end Window
end Virial.RandomMatching.Connected
