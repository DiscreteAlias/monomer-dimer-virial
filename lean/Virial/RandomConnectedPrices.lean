import Virial.RandomConnectedProducts

/-!
# A replacement price for any list extending a frozen assignment

The price is zero on type conflicts and inconsistent unions. For a
realizable union it multiplies one reciprocal class size for each new
source. The witness used in the definition has no effect on that product.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}

namespace Residual
variable {d k : ℕ} {u v : Stub n r → Fin d} {a b : Prescription n r}
  {p : Pairing n r} {w : ℝ}

def sources (a : Prescription n r) := (a.map Prod.fst).toFinset

theorem mem_sources {x : Stub n r} : x ∈ sources a ↔ ∃ e ∈ a, e.1 = x := by
  exact List.mem_toFinset.trans List.mem_map

theorem sources_append (a b : Prescription n r) : sources (a ++ b) = sources a ∪ sources b := by
  simp [sources]

theorem sources_word (p : Pairing n r) (s : EdgeSet n r) : sources (word p s) = s := by
  simp [sources,word,List.map_map,Function.comp_def]

theorem list_weight (P : Law (Pairing n r)) (hp : Fits a p) :
    prob P a = Lift.weight P p (sources a) := by
  have he (q : Pairing n r) : Fits a q ↔ Fits (word p (sources a)) q := by
    rw [word_fits_iff]
    constructor
    · intro h x hx
      obtain ⟨e,he,rfl⟩ := mem_sources.mp hx
      exact (h e he).trans (hp e he).symm
    · intro h e he
      exact (h e.1 (mem_sources.mpr ⟨e,he,rfl⟩)).trans (hp e he)
  unfold Lift.weight prob expectation
  simp only [he]

def realizes (u v : Stub n r → Fin d) (a : Prescription n r) :=
  ∃ p : Pairing n r, (∀ x, v (p x) = u x) ∧ Fits a p

def price (u v : Stub n r → Fin d) (a b : Prescription n r) :=
  if h : realizes u v (a ++ b) then
    Noise.independent u v (Classical.choose h) (sources b \ sources a)
  else 0

theorem price_eq (hp : Fits (a ++ b) p) (ht : ∀ x, v (p x) = u x) :
    price u v a b = Noise.independent u v p (sources b \ sources a) := by
  have hr : realizes u v (a ++ b) := ⟨p,ht,hp⟩
  rw [price,dif_pos hr]
  unfold Noise.independent
  refine prod_congr rfl fun x hx => ?_
  obtain ⟨e,he,rfl⟩ := mem_sources.mp (mem_sdiff.mp hx).1
  have hh := List.mem_append.mpr (Or.inr he : e ∈ a ∨ e ∈ b)
  rw [(Classical.choose_spec hr).2 e hh,hp e hh]

theorem price_bound (hA : 0 ≤ A) (hn : 0 < n)
    (hw : ∀ p, P.mass p = if ∀ x, v (p x) = u x then w else 0)
    (hv : Noise.large v A) (hk : (sources (a ++ b)).card ≤ k)
    (ha : A*k ≤ (n:ℝ)) (hf : k*(A/n*k) ≤ (1:ℝ)/2) :
    (1-k*(A/n*k)) * (prob P a * price u v a b) ≤ prob P (a ++ b) ∧
      prob P (a ++ b) ≤ (1+2*(k*(A/n*k))) * (prob P a * price u v a b) := by
  by_cases h : realizes u v (a ++ b)
  · obtain ⟨p,ht,hp⟩ := h
    have hu : sources a ∪ (sources b \ sources a) = sources (a ++ b) := by
      rw [sources_append]
      ext
      simp
    have hd : Disjoint (sources a) (sources b \ sources a) :=
      disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hy).2 hx
    have h0 : Fits a p := fun e he => hp e (List.mem_append.mpr (Or.inl he))
    rw [price_eq hp ht,list_weight P h0,list_weight P hp,← hu]
    rw [← hu] at hk
    exact product_bound hA hn hw hv p ht hk ha hf hd
  · have hz : prob P (a ++ b) = 0 := by
      by_contra he
      obtain ⟨p,hp,ht⟩ := witness_of_prob (lt_of_le_of_ne (Lift.nonneg _ _) (Ne.symm he))
      apply h
      refine ⟨p,?_,ht⟩
      by_contra ht'
      rw [hw,if_neg ht'] at hp
      exact lt_irrefl _ hp
    simp [price,h,hz]

end Residual

end Virial.RandomMatching.Connected
