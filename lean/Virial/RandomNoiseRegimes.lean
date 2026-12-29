import Virial.RandomNoiseSublinear

/-! Interpret the value of the optimum. Cospectrality is handled with the
actual graph trace formula, while a nonzero attenuation preserves any
finite coordinate difference. -/
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift Bass

variable {r : ℕ} {F G : Base r} {a : ℝ}

theorem trace_spectral (h : F.characteristic = G.characteristic) (j : ℕ) :
    ((nonbacktracking F.graph)^(2*j)).trace = ((nonbacktracking G.graph)^(2*j)).trace := by
  have he := congrArg Polynomial.roots h
  unfold Base.characteristic at he
  rw [(hermitian F.graph).roots_charpoly_eq_eigenvalues,
      (hermitian G.graph).roots_charpoly_eq_eigenvalues] at he
  have hc : Fintype.card (Fin F.order) = Fintype.card (Fin G.order) := by
    simpa using congrArg Multiset.card he
  have hs := congrArg (fun v : Multiset ℝ =>
    (v.map (fun x => powerSum ((r:ℝ)-1) x (2*j))).sum) he
  dsimp only at hs
  rw [Multiset.map_map,Multiset.map_map] at hs
  rw [trace_formula F.graph F.regular, trace_formula G.graph G.regular,
    dart_card F.graph F.regular, dart_card G.graph G.regular,hc]
  congr 1

theorem means_spectral (hd : 3 ≤ r) (ha : 0 ≤ a) (hu : a ≤ 1)
    (h : F.characteristic = G.characteristic) :
    (F.profile hd ha hu).means = (G.profile hd ha hu).means := by
  apply means_ext
  intro i
  unfold Base.profile
  rw [graph_rates,graph_rates,trace_spectral h]

theorem means_distinct (hd : 3 ≤ r) (ha : 0 < a) (hu : a ≤ 1)
    (h : F.characteristic ≠ G.characteristic) :
    (F.profile hd ha.le hu).means ≠ (G.profile hd ha.le hu).means := by
  intro he
  have hm : model hd F = model hd G := by
    apply means_ext
    intro i
    rw [model_formula,model_formula]
    by_cases hi : i = 0
    · simp [hi]
    rw [if_neg hi,if_neg hi]
    have hx := congrArg (fun x : Means => x.rate i) he
    unfold Base.profile at hx
    dsimp only at hx
    rw [graph_rates,graph_rates,if_neg hi,if_neg hi] at hx
    exact mul_left_cancel₀ (show (a^2)^(i+1) ≠ 0 by positivity) (add_left_cancel hx)
  have hs : Inverse.Separated (model hd F) (model hd G) :=
    Profile.noiseless_separation (zero_lt_one.trans (q_pos hd))
      (mt (Base.characteristic_eq hd zero_le_one le_rfl) h)
  have hz := limit_vanish hs
  rw [hm,limit_self] at hz
  exact one_ne_zero hz

theorem limit_strict {μ ν : Means} (hne : μ ≠ ν) : limitRisk μ ν < 1 := by
  have hx : ∃ i, μ.rate i ≠ ν.rate i := by
    by_contra! h
    exact hne (means_ext h)
  obtain ⟨i,hi⟩ := hx
  have hs : Real.sqrt (μ.rate i) ≠ Real.sqrt (ν.rate i) := by
    intro he
    apply hi
    rw [← Real.sq_sqrt (μ.nonneg i), he, Real.sq_sqrt (ν.nonneg i)]
  have hp : 0 < energy μ ν i := sq_pos_of_ne_zero (sub_ne_zero.mpr hs)
  have ht : 0 < ∑ j ∈ range (i+1), energy μ ν j := hp.trans_le
    (single_le_sum (f := energy μ ν) (fun j _ => sq_nonneg _) (mem_range.mpr (by omega)))
  refine ((limit_le_prefix μ ν (i+1)).trans (overlap_affinity _ _)).trans_lt ?_
  rw [product_affinity,Real.exp_lt_one_iff]
  linarith

/-- The limiting error sum is one exactly at complete deletion or for equal
adjacency characteristic polynomials. -/
theorem unit_iff (F G : Base r) (hd : 3 ≤ r) (ha : 0 ≤ a) (hu : a ≤ 1) :
    limitRisk (F.profile hd ha hu).means (G.profile hd ha hu).means = 1 ↔
      a = 0 ∨ F.characteristic = G.characteristic := by
  constructor
  · intro he
    by_contra! h
    exact (limit_strict (means_distinct hd (lt_of_le_of_ne ha (Ne.symm h.1)) hu h.2)).ne he
  · rintro (he|he)
    · subst a
      rw [means_zero F G hd,limit_self]
    · rw [means_spectral hd ha hu he,limit_self]

/-- A strictly positive subcritical retention still allows some discrimination. -/
theorem intermediate (hd : 3 ≤ r) (ha : 0 < a) (hu : a ≤ 1)
    (hne : F.characteristic ≠ G.characteristic)
    (hh : ∀ z ∈ Profile.changed (F.profile hd ha.le hu) (G.profile hd ha.le hu),
      a * Real.sqrt ‖z‖ < Real.sqrt ((r:ℝ)-1)) :
    0 < limitRisk (F.profile hd ha.le hu).means (G.profile hd ha.le hu).means ∧
      limitRisk (F.profile hd ha.le hu).means (G.profile hd ha.le hu).means < 1 := by
  have hs := Profile.summable_of_hidden (zero_lt_one.trans (q_pos hd)) ha.le
    (mt (Base.characteristic_eq hd ha.le hu) hne) hh
  obtain ⟨ε,he,h⟩ := subcritical_test_bound _ _ hs
  refine ⟨he.trans_le (le_ciInf fun m => ?_),limit_strict (means_distinct hd ha hu hne)⟩
  unfold prefixRisk
  rw [← overlap_opt]
  exact h m _

/-- A zero limiting overlap is equivalent to the visible-root condition,
including both retention endpoints and without a spectral inequality assumption. -/
theorem zero_iff (F G : Base r) (hd : 3 ≤ r) (ha : 0 ≤ a) (hu : a ≤ 1) :
    limitRisk (F.profile hd ha hu).means (G.profile hd ha hu).means = 0 ↔
      ∃ z ∈ Profile.changed (F.profile hd ha hu) (G.profile hd ha hu),
        Real.sqrt ((r:ℝ)-1) ≤ a * Real.sqrt ‖z‖ := by
  refine ⟨fun hz => ?_,fun hv =>
    limit_vanish (Profile.separated_of_visible (zero_lt_one.trans (q_pos hd)) ha hv)⟩
  have he : ¬(a = 0 ∨ F.characteristic = G.characteristic) := by
    intro h
    exact zero_ne_one (hz.symm.trans ((unit_iff F G hd ha hu).mpr h))
  by_contra! h
  have hp := (intermediate hd (lt_of_le_of_ne ha (Ne.symm (not_or.mp he).1)) hu
    (not_or.mp he).2 h).1
  exact hp.ne' hz

end Virial.RandomMatching.Inverse.Noise
