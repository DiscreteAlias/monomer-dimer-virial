import Virial.RandomNoiseReduction

/-! At complete deletion the entire conditioned distribution forgets
the base. At full retention the ordinary growing-window theorem applies. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Bass
variable {n r : ℕ} {l : Filter ℕ} {F G : Base r}

theorem mix_const {X Y : Type} [Fintype X] [Fintype Y] (P : Law X)
    {K : X → Law Y} {Q : Law Y} (h : ∀ x, P.mass x ≠ 0 → K x = Q) : mix P K = Q := by
  apply law_ext
  intro y
  calc
    _ = ∑ x, P.mass x * Q.mass y := by
      refine sum_congr rfl fun x _ => ?_
      by_cases he : P.mass x = 0
      · simp [he]
      rw [h x he]
    _ = _ := by rw [← sum_mul,Lift.total,one_mul]

theorem none_removed (P : Law (Pairing n r)) : before P (show (0:ℝ) ≤ 1 by norm_num) = P := by
  apply mix_const
  intro D hD
  have hx := deletion_size hD
  have he : D = ∅ := card_eq_zero.mp (by simpa [removed] using hx)
  subst D
  apply scatter_stationary
  intro p q h
  have hr := (rematch_support ∅ p q).mp ((scatter_pos _ p q).mpr h)
  rw [show q = p from Equiv.ext (fun x => hr x (notMem_empty _))]

theorem all_removed (P : Law (Pairing n r)) : before P (le_refl (0:ℝ)) =
    uniform univ (show (univ : Finset (Pairing n r)).Nonempty from
      ⟨Equiv.refl _,mem_univ _⟩) := by
  apply mix_const
  intro D hD
  have hx := deletion_size hD
  have he : D = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [hx,removed,sub_zero,one_mul,Nat.floor_natCast]; simp [Stub])
  subst D
  apply mix_const
  intro p _
  apply law_ext
  intro q
  have hf : fiber (exposed (univ : EdgeSet n r)) p = univ := by
    ext w; simp [mem_fiber,exposed]
  simp only [rematch,scatter,uniform,hf,mem_univ,if_true]

theorem same_at_zero (F G : Base r) (hd : 3 ≤ r) :
    experiment F hd (le_refl (0:ℝ)) = experiment G hd (le_refl (0:ℝ)) := by
  funext n
  rw [experiment,experiment,all_removed,all_removed]

theorem identical [l.NeBot] (P : (n : ℕ) → Law (Pairing n r)) (k : ℕ → ℕ) :
    ¬tests P P k l := by
  rintro ⟨A,hA⟩
  obtain ⟨n,hn⟩ := (hA.eventually (gt_mem_nhds (zero_lt_one' ℝ))).exists
  apply (not_le.mpr hn)
  rw [← one (P n)]
  apply error_union
  intro x _
  by_cases h : observation x (k n) ∈ A n
  · exact Or.inr h
  · exact Or.inl h

theorem threshold_zero [l.NeBot] (F G : Base r) (hd : 3 ≤ r) (k : ℕ → ℕ) :
    tests (experiment F hd (le_refl (0:ℝ))) (experiment G hd (le_refl (0:ℝ))) k l ↔
      ∃ z ∈ Profile.changed (F.profile hd (le_refl (0:ℝ)) zero_le_one)
          (G.profile hd (le_refl (0:ℝ)) zero_le_one),
        Real.sqrt ((r:ℝ)-1) ≤ 0 * Real.sqrt ‖z‖ := by
  rw [same_at_zero F G hd]
  constructor
  · exact fun ht => (identical _ _ ht).elim
  · rintro ⟨z,_,hz⟩
    have h : (3:ℝ) ≤ r := by exact_mod_cast hd
    rw [zero_mul] at hz
    exact ((Real.sqrt_pos.mpr (show (0:ℝ) < r-1 by linarith)).not_ge hz).elim

theorem target_one (F : Base r) (hd : 3 ≤ r) :
    target F hd zero_le_one le_rfl = model hd F := by
  have he : (target F hd zero_le_one le_rfl).rate = (model hd F).rate := by
    funext i
    by_cases hi : i = 0
    · subst i
      have h : (model hd F).rate 0 = 0 := rfl
      rw [h]
      simp [target,withPairs,pairRate]
    · simp only [target,withPairs,if_neg hi,model]
  generalize target F hd zero_le_one le_rfl = u at he ⊢
  generalize model hd F = v at he ⊢
  cases u; cases v; congr 1

theorem forward_one (hd : 3 ≤ r) (hl : l ≤ atTop)
    (hs : ∀ᶠ n in l, admissible F n) : Forward F hd zero_le_one le_rfl l := by
  obtain ⟨c,hc,ε,hε,hp⟩ := (lift_cover (F := F) (law := canonical F hd) hl hd
    (hs.mono fun _ h => canonical_lift hd h)).cycles
  unfold Forward
  rw [target_one]
  refine ⟨c,hc,ε,hε,?_⟩
  filter_upwards [hp,hs] with n he ha
  intro m _ hm E
  rw [none_removed]
  obtain ⟨N,D,u,v,hu,hsep,_⟩ := (canonical_lift hd ha).certified.data
  have hx : eventMass (canonical F hd n) ((fun p => counts p m) ⁻¹' E) =
      eventMass (canonical F hd n) ((fun p => inventory p m) ⁻¹' E) := by
    rw [eventMass,eventMass,tsum_fintype,tsum_fintype]
    refine sum_congr rfl fun p _ => ?_
    by_cases ht : (canonical F hd n).mass p = 0
    · simp [Set.indicator,ht]
    · simp [Set.indicator,counts_eq (hu.simplePair hsep ht)]
  rw [hx]
  exact (he m hm).2 E

theorem threshold_one [l.NeBot] (hd : 3 ≤ r) (hl : l ≤ atTop)
    (hne : F.characteristic ≠ G.characteristic)
    (hF : ∀ᶠ n in l, admissible F n) (hG : ∀ᶠ n in l, admissible G n) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ → ℕ, Tendsto k l atTop → logRange l k c →
      (tests (experiment F hd zero_le_one) (experiment G hd zero_le_one) k l ↔
        ∃ z ∈ Profile.changed (F.profile hd zero_le_one le_rfl) (G.profile hd zero_le_one le_rfl),
          Real.sqrt ((r:ℝ)-1) ≤ 1 * Real.sqrt ‖z‖) :=
  threshold_of_forward hd hl zero_le_one le_rfl hne hF hG (forward_one hd hl hF)
    (forward_one hd hl hG)

end Virial.RandomMatching.Inverse.Noise
