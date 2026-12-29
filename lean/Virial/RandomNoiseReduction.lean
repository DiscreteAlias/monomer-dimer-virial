import Virial.RandomNoiseMixture
import Virial.RandomNoiseThreshold

/-! From conditional mean estimates to the joint Poisson window. The masks
with small classes or inaccurate means are charged their actual probability. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Bass
variable {r n m d N : ℕ} {u v : Stub n r → Fin d} {P : Law (Pairing n r)}
  {A ε δ a : ℝ} {ρ : Means} {l : Filter ℕ} {F G : Base r}

def reliable (u : Stub n r → Fin d) (p : Pairing n r) (A : ℝ)
    (ρ : Means) (m : ℕ) (ε : ℝ) (D : EdgeSet n r) :=
  large (pooled u D) A ∧ drift (scatter (pooled u D) p) ρ m ≤ ε

theorem pooled_bound (h : Uniform P u v N)
    (t : ℕ) (ht : t ≤ n*r) (hA : 0 ≤ A) (he : 0 ≤ ε)
    (hn : envelope r A ^ 42 ≤ (n:ℝ)) (hm : 2*(m:ℝ) ≤ radius r A * Real.log n)
    (hd : ∀ p, P.mass p ≠ 0 → eventMass (deletions n r t ht)
      {S | ¬reliable u p A ρ m ε S} ≤ δ) :
    NearLaw (raw P t ht) (fun p => counts p m) (productLaw ρ m) (δ + (2*ε + slack n)) := by
  rw [raw_pool h]
  intro E
  refine (mix_abs _ _ _ _).trans (avg_le _ ?_)
  intro p hp
  apply mix_good _ _ _ (by unfold slack; positivity) (hd p hp) _ E
  intro S hS
  have hb : reliable u p A ρ m ε S := by exact not_not.mp hS
  exact block_bound hA (block_scatter p hb.1) hn hm hb.2

def MeanControl (F : Base r) (hd : 3 ≤ r) (ha : 0 ≤ a) (hu : a ≤ 1) (l : Filter ℕ) :=
  ∃ A c : ℝ, 0 ≤ A ∧ 0 < c ∧ ∃ ε δ : ℕ → ℝ, Tendsto ε l (𝓝 0) ∧ Tendsto δ l (𝓝 0) ∧
    ∀ᶠ n in l, ∃ (d N : ℕ) (u v : Stub n r → Fin d),
      Uniform (canonical F hd n) u v N ∧ 0 ≤ ε n ∧
      ∀ m : ℕ, 0 < m → 2*(m:ℝ) ≤ c * Real.log n →
      ∀ p, (canonical F hd n).mass p ≠ 0 →
        eventMass (deletions n r _ (removed_le n r ha))
          {S | ¬reliable u p A (target F hd ha hu) m (ε n) S} ≤ δ n

theorem forward_of_means (hd : 3 ≤ r) (hl : l ≤ atTop)
    (ha : 0 ≤ a) (hu : a ≤ 1) (h : MeanControl F hd ha hu l) : Forward F hd ha hu l := by
  obtain ⟨A,c,hA,hc,ε,δ,he,hδ,hw⟩ := h
  refine ⟨min c (radius r A),lt_min hc (radius_pos r hA),
    fun n => δ n + (2*ε n + slack n),?_,?_⟩
  · simpa using hδ.add ((he.const_mul 2).add (slack_zero.mono_left hl))
  have hn : ∀ᶠ n : ℕ in l, envelope r A ^ 42 ≤ (n:ℝ) :=
    (cast_top.mono_left hl).eventually (eventually_ge_atTop _)
  filter_upwards [hw,hn,(eventually_ge_atTop 1).filter_mono hl] with n h' hn' hp
  obtain ⟨d,N,u,v,hv,he',hm⟩ := h'
  intro m hm' hk
  have hx : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hp)
  exact pooled_bound hv _ (removed_le n r ha) hA he' hn'
    (hk.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hx))
    (hm _ hm' (hk.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hx)))

theorem threshold_of_means [l.NeBot] (hd : 3 ≤ r) (hl : l ≤ atTop)
    (ha : 0 ≤ a) (hu : a ≤ 1) (hne : F.characteristic ≠ G.characteristic)
    (hF : ∀ᶠ n in l, admissible F n) (hG : ∀ᶠ n in l, admissible G n)
    (p : MeanControl F hd ha hu l) (q : MeanControl G hd ha hu l) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ → ℕ, Tendsto k l atTop → logRange l k c →
      (tests (experiment F hd ha) (experiment G hd ha) k l ↔
        ∃ z ∈ Profile.changed (F.profile hd ha hu) (G.profile hd ha hu),
          Real.sqrt ((r:ℝ)-1) ≤ a * Real.sqrt ‖z‖) :=
  threshold_of_forward hd hl ha hu hne hF hG (forward_of_means hd hl ha hu p)
    (forward_of_means hd hl ha hu q)

end Virial.RandomMatching.Inverse.Noise
