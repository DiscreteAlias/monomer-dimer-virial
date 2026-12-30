import Virial.RandomConnectedPlant

/-!
# Querying exactly the two sets of stubs involved in a planting

A transcript records the original mates at the prescribed sources and
the original preimages of the prescribed targets. Conditioning on this
random set of pairs is justified by proving equality of its fibres.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}


variable {p q w : Pairing n r} {s : EdgeSet n r}

/-- The target at x in s is w x. -/
def queried (w : Pairing n r) (s : EdgeSet n r) (p : Pairing n r) :=
  s ∪ (s.image w).image p.symm

def recordPairs (w : Pairing n r) (s : EdgeSet n r) (p : Pairing n r) :=
  word p (queried w s p)

theorem query_card (w p : Pairing n r) (s : EdgeSet n r) :
    (queried w s p).card ≤ 2 * s.card := by
  unfold queried
  refine (card_union_le _ _).trans ?_
  rw [card_image_of_injective _ p.symm.injective, card_image_of_injective _ w.injective,
    two_mul]

theorem query_sources (w p : Pairing n r) (s : EdgeSet n r) :
    s ⊆ queried w s p := subset_union_left

theorem query_targets (w p : Pairing n r) (s : EdgeSet n r) :
    (queried w s p).image p = s.image p ∪ s.image w := by
  simp only [queried,image_union,image_image,Function.comp_def,p.apply_symm_apply]
  simp

theorem record_fiber (w p q : Pairing n r) (s : EdgeSet n r) :
    Fits (recordPairs w s p) q ↔ recordPairs w s q = recordPairs w s p := by
  constructor
  · intro h
    have he := (word_fits_iff p q _).mp h
    have hi (y) (hy : y ∈ s.image w) : q.symm y = p.symm y := by
      apply q.injective
      rw [q.apply_symm_apply, he _ (mem_union_right _ (mem_image_of_mem _ hy)),
        p.apply_symm_apply]
    have hu : queried w s q = queried w s p := by
      unfold queried
      rw [image_congr hi]
    unfold recordPairs
    rw [hu]
    exact (word_eq_of_fits h).symm
  · intro h
    rw [← h]
    exact word_self _ _

theorem untouched (w p : Pairing n r) (s : EdgeSet n r) (x : Stub n r)
    (hx : x ∉ queried w s p) : force (word w s) p x = p x := by
  apply force_keeps
  intro d hd
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hd
  have hy' := mem_toList.mp hy
  constructor
  · intro he
    change x = y at he
    exact hx (he.symm ▸ query_sources w p s hy')
  · intro he
    apply hx
    apply mem_union_right
    exact mem_image.mpr ⟨w y,mem_image_of_mem w hy',p.symm_apply_eq.mpr he.symm⟩

/-- The frozen inputs and outputs on both sides of the switch agree.
Consequently projecting these sets onto any vertex preserves its degree. -/
theorem frozen_targets (w p : Pairing n r) (s : EdgeSet n r) :
    (queried w s p).image (force (word w s) p) = (queried w s p).image p := by
  let z := force (word w s) p
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨p.symm (z x),?_,p.apply_symm_apply _⟩
    by_contra hn
    have he : z (p.symm (z x)) = z x :=
      (untouched w p s _ hn).trans (p.apply_symm_apply _)
    exact hn ((z.injective he).symm ▸ hx)
  · rw [card_image_of_injective _ p.injective, card_image_of_injective _ z.injective]

def rewire (w p : Pairing n r) (s : EdgeSet n r) : Pairing n r :=
  (force (word w s) p).trans p.symm

theorem rewire_support (w p : Pairing n r) (s : EdgeSet n r) :
    (queried w s p).image (rewire w p s) = queried w s p := by
  have he := congrArg (fun E : EdgeSet n r => E.image p.symm) (frozen_targets w p s)
  simp only [image_image, Function.comp_def, p.symm_apply_apply] at he
  simpa [rewire,Function.comp_def] using he

/-- On the entire fibre the same permutation of queried sources suffices. -/
theorem rewire_eq (h : Fits (recordPairs w s p) q) :
    force (word w s) q = Noise.pre (rewire w p s) q := by
  let σ := p.symm.trans q
  have he (d) (hd : d ∈ word w s) : σ d.2 = d.2 := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hd
    change q (p.symm (w y)) = w y
    have hh : p.symm (w y) ∈ queried w s p :=
      mem_union_right _ (mem_image_of_mem _ (mem_image_of_mem _ (mem_toList.mp hy)))
    rw [(word_fits_iff _ _ _).mp h _ hh,p.apply_symm_apply]
  have hp : p.trans σ = q := by
    apply Equiv.ext
    intro x
    simp [σ]
  have ht := force_relabel (word w s) p σ he
  rw [hp] at ht
  exact ht

theorem rewire_fit (w p q : Pairing n r) (s : EdgeSet n r) :
    Fits (word (force (word w s) p) (queried w s p)) (Noise.pre (rewire w p s) q) ↔
       Fits (recordPairs w s p) q := by
  rw [recordPairs, word_fits_iff, word_fits_iff]
  let τ := rewire w p s
  have he (x) : force (word w s) p x = p (τ x) := (p.apply_symm_apply _).symm
  constructor
  · intro h x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (show x ∈ (queried w s p).image τ by
      rw [show τ = rewire w p s from rfl,rewire_support]; exact hx)
    exact (h y hy).trans (he y)
  · intro h x hx
    have hτ : τ x ∈ queried w s p := by
      simpa only [rewire_support] using mem_image_of_mem (rewire w p s) hx
    exact (h _ hτ).trans (he x).symm

theorem witness_of_prob {a : Prescription n r} (ha : 0 < prob P a) :
    ∃ w, 0 < P.mass w ∧ Fits a w := by
  by_contra! hn
  apply ha.not_ge
  unfold prob expectation
  refine sum_nonpos fun w _ => ?_
  dsimp only
  by_cases hw : 0 < P.mass w
  · simp [hn w hw]
  · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hw) (by split <;> norm_num)

theorem rewire_mass (hP : Blocks P A) (hp : 0 < P.mass p)
    (ha : 0 < prob P (word w s)) (q : Pairing n r) :
    P.mass (Noise.pre (rewire w p s) q) = P.mass q := by
  obtain ⟨b,u,v,c,_,hc⟩ := hP
  obtain ⟨z,hz,hf⟩ := witness_of_prob ha
  have typed' (y : Pairing n r) (hy : 0 < P.mass y) : y ∈ types u v := by
    apply typed.mpr
    by_contra h
    rw [hc,if_neg h] at hy
    exact lt_irrefl _ hy
  have ht := typed.mp (force_typed (typed' z hz) hf (typed' p hp))
  let τ := rewire w p s
  have hu (x) : u (τ x) = u x := by
    rw [← typed.mp (typed' p hp) (τ x)]
    change v (p (p.symm (force (word w s) p x))) = _
    rw [p.apply_symm_apply,ht]
  have hiff : (∀ x, v (Noise.pre τ q x) = u x) ↔ ∀ x, v (q x) = u x := by
    change (∀ x, v (q (τ x)) = u x) ↔ _
    constructor
    · intro h x
      obtain ⟨y,rfl⟩ := τ.surjective x
      rw [h,hu]
    · exact fun h x => (h _).trans (hu x)
  rw [hc,hc q,if_congr hiff rfl rfl]

/-- Exact law of the forced graph on one original transcript. The right
side fixes only the changed assignment on the same source set. -/
theorem transcript_transport (hP : Blocks P A) (hp : 0 < P.mass p)
    (ha : 0 < prob P (word w s)) (f : Pairing n r → ℝ) :
    expectation P (fun q => if Fits (recordPairs w s p) q then f (force (word w s) q) else 0) =
    expectation P (fun q => if Fits (word (force (word w s) p) (queried w s p)) q
      then f q else 0) := by
  unfold expectation
  conv_rhs => rw [← Equiv.sum_comp (Noise.pre (rewire w p s))]
  refine sum_congr rfl fun q _ => ?_
  dsimp only
  rw [rewire_mass hP hp ha,if_congr (rewire_fit w p q s) rfl rfl]
  by_cases h : Fits (recordPairs w s p) q
  · rw [if_pos h,if_pos h,rewire_eq h]
  · rw [if_neg h,if_neg h]

end Virial.RandomMatching.Connected
