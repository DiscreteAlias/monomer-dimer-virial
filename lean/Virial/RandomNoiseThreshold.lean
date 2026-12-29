import Virial.RandomNoiseWindow

/-! The count experiment under exact-size deletion, uniform bipartite
rematching and global conditioning. This reduction isolates the unconditioned
cycle law. The two sides have the same nominal retention. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Bass
variable {r n : ℕ} {l : Filter ℕ} {F G : Base r} {a : ℝ}

def experiment (F : Base r) (hd : 3 ≤ r) (ha : 0 ≤ a) (n : ℕ) :=
  simpleLaw (before (canonical F hd n) ha)

theorem atom {X : Type} [Fintype X] (P : Law X) : ∃ x, 0 < P.mass x := by
  by_contra! h
  have ht : ∑ x, P.mass x ≤ 0 := sum_nonpos fun x _ => h x
  rw [Lift.total] at ht
  exact one_pos.not_ge ht

theorem remains (P : Law (Pairing n r)) (ha : 0 ≤ a) (p : Pairing n r)
    (h : 0 < P.mass p) : 0 < (before P ha).mass p := by
  let Q := deletions n r _ (removed_le n r ha)
  obtain ⟨D,hD⟩ := atom Q
  have hv : 0 < (mix P (rematch D)).mass p :=
    sum_pos' (fun q _ => mul_nonneg (P.nonneg _) ((rematch D q).nonneg _))
      ⟨p,mem_univ _,mul_pos h ((rematch_support D p p).mpr (fun _ _ => rfl))⟩
  exact sum_pos' (fun d _ => mul_nonneg (Q.nonneg d) ((mix P (rematch d)).nonneg _))
    ⟨D,mem_univ _,mul_pos hD hv⟩

theorem positive (hd : 3 ≤ r) (ha : 0 ≤ a) (h : admissible F n) :
    0 < eventMass (before (canonical F hd n) ha) (simples n r) := by
  have he := (canonical_lift hd h).certified
  obtain ⟨N,D,u,v,hu,hsep,_⟩ := he.data
  obtain ⟨p,hp⟩ := atom (canonical F hd n)
  have hs : p ∈ simples n r := hu.simplePair hsep hp.ne'
  rw [eventMass,tsum_fintype]
  refine sum_pos' ?_ ⟨p,mem_univ _,?_⟩
  · intro x _
    by_cases hx : x ∈ simples n r
    · rw [Set.indicator_of_mem hx]; exact Law.nonneg _ _
    · rw [Set.indicator_of_notMem hx]
  · rw [Set.indicator_of_mem hs]
    exact remains _ ha _ hp

theorem sample (hd : 3 ≤ r) (ha : 0 ≤ a) (h : admissible F n) (E : Set (Pairing n r)) :
    eventMass (experiment F hd ha n) E =
    eventMass (before (canonical F hd n) ha) (simples n r ∩ E) /
      eventMass (before (canonical F hd n) ha) (simples n r) := by
  rw [experiment,simpleLaw,dif_pos (positive hd ha h),condition_event]

def pairRate (r : ℕ) (a : ℝ) := (1-a^2)*((r:ℝ)-1)^2/2

theorem rate_nonneg (r : ℕ) (ha : 0 ≤ a) (hu : a ≤ 1) : 0 ≤ pairRate r a :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ ha hu)) (sq_nonneg _)) (by norm_num)

def target (F : Base r) (hd : 3 ≤ r) (ha : 0 ≤ a) (hu : a ≤ 1) :=
  withPairs (F.profile hd ha hu).means _ (rate_nonneg r ha hu)

def Forward (F : Base r) (hd : 3 ≤ r) (ha : 0 ≤ a) (hu : a ≤ 1) (l : Filter ℕ) :=
  RawWindow (fun n => before (canonical F hd n) ha) (target F hd ha hu) l

theorem ready_of_forward (hd : 3 ≤ r) (hl : l ≤ atTop) (ha : 0 ≤ a) (hu : a ≤ 1)
    (hs : ∀ᶠ n in l, admissible F n) (hf : Forward F hd ha hu l) :
    Ready (experiment F hd ha) (F.profile hd ha hu).means l := by
  obtain ⟨A,hA,hb⟩ := (lift_cover (F := F) (law := canonical F hd) hl hd
    (hs.mono fun _ h => canonical_lift hd h)).blocks
  exact transfer (P := fun n => before (canonical F hd n) ha) hd hl rfl
    (rate_nonneg r ha hu) ⟨A,hA,hb.mono fun n h => raw_symmetry h.symmetry _ (removed_le n r ha)⟩ hf

theorem threshold_of_forward [l.NeBot] (hd : 3 ≤ r) (hl : l ≤ atTop)
    (ha : 0 ≤ a) (hu : a ≤ 1) (hne : F.characteristic ≠ G.characteristic)
    (hF : ∀ᶠ n in l, admissible F n) (hG : ∀ᶠ n in l, admissible G n)
    (p : Forward F hd ha hu l) (q : Forward G hd ha hu l) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ → ℕ, Tendsto k l atTop → logRange l k c →
      (tests (experiment F hd ha) (experiment G hd ha) k l ↔
        ∃ z ∈ Profile.changed (F.profile hd ha hu) (G.profile hd ha hu),
          Real.sqrt ((r:ℝ)-1) ≤ a * Real.sqrt ‖z‖) := by
  obtain ⟨c,hc,hp⟩ := ready_of_forward hd hl ha hu hF p
  obtain ⟨d,hc',hq⟩ := ready_of_forward hd hl ha hu hG q
  refine ⟨min c d,lt_min hc hc',?_⟩
  intro k hg hk
  obtain ⟨hk',S,δ,h₁⟩ := hp k hg (restrict_range hl (min_le_left _ _) hk)
  obtain ⟨_,U,η,h₂⟩ := hq k hg (restrict_range hl (min_le_right _ _) hk)
  exact spectral_test_iff hd hl hg hk' ha
    (mt (Base.characteristic_eq hd ha hu) hne) h₁ h₂

end Virial.RandomMatching.Inverse.Noise
