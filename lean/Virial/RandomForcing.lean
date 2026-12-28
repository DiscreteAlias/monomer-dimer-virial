import Virial.RandomPairing

/-!
# Conditioning a uniform permutation by swaps

Prescribe a list of input and output pairs. Each step exchanges the output
at a prescribed input with the desired output. Relabelling the other outputs
commutes with the algorithm and acts transitively on the completions.
Thus every completion has the same number of preimages.
-/

noncomputable section
open Finset
open scoped Classical

namespace Virial.RandomMatching.Forcing

variable {α : Type*}

/-- A permutation realizing all the prescribed pairs. -/
def Fits (s : List (α × α)) (p : Equiv.Perm α) : Prop :=
  ∀ d ∈ s, p d.1 = d.2

/-- Equal inputs must have equal outputs and conversely. Repetition of
the very same prescription is harmless. -/
def Consistent (s : List (α × α)) : Prop :=
  ∀ d ∈ s, ∀ e ∈ s, d.1 = e.1 ↔ d.2 = e.2

theorem consistent_of_fits {s : List (α × α)} {p : Equiv.Perm α} (h : Fits s p) :
    Consistent s := by
  intro d hd e he
  rw [← h d hd, ← h e he, p.injective.eq_iff]

variable [DecidableEq α]

/-- Exchange the outputs at x and at the current preimage of y. -/
def step (p : Equiv.Perm α) (x y : α) : Equiv.Perm α :=
  (Equiv.swap x (p.symm y)).trans p

theorem step_hits (p : Equiv.Perm α) (x y : α) : step p x y x = y := by
  simp [step]

theorem step_keeps (p : Equiv.Perm α) {x y z : α} (hx : z ≠ x) (hy : p z ≠ y) :
    step p x y z = p z := by
  have h : z ≠ p.symm y := by
    intro hz
    apply hy
    rw [hz, Equiv.apply_symm_apply]
  change p (Equiv.swap x (p.symm y) z) = p z
  rw [Equiv.swap_apply_of_ne_of_ne hx h]

/-- Force the tail first, then the head. The law below holds for every order. -/
def force : List (α × α) → Equiv.Perm α → Equiv.Perm α
  | [], p => p
  | e :: s, p => step (force s p) e.1 e.2

theorem force_fits (s : List (α × α)) (hs : Consistent s) (p : Equiv.Perm α) :
    Fits s (force s p) := by
  induction s with
  | nil => simp [Fits]
  | cons e s ih =>
    have he : e ∈ e :: s := List.mem_cons.mpr (Or.inl rfl)
    have inc (d : α × α) (hd : d ∈ s) : d ∈ e :: s :=
      List.mem_cons.mpr (Or.inr hd)
    have ht : Fits s (force s p) :=
      ih (fun a ha b hb => hs a (inc a ha) b (inc b hb))
    intro d hd
    change step (force s p) e.1 e.2 d.1 = d.2
    rcases List.mem_cons.mp hd with h | hd'
    · rw [h, step_hits]
    have hde := hs d (inc d hd') e he
    by_cases hx : d.1 = e.1
    · rw [hx, hde.mp hx, step_hits]
    have hy : force s p d.1 ≠ e.2 := by
      rw [ht d hd']
      exact fun h' => hx (hde.mpr h')
    rw [step_keeps (force s p) hx hy, ht d hd']

/-- An old pair disjoint on both sides survives every swap. -/
theorem force_keeps (s : List (α × α)) (p : Equiv.Perm α) (z : α)
    (h : ∀ e ∈ s, z ≠ e.1 ∧ p z ≠ e.2) : force s p z = p z := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    have ht : force s p z = p z :=
      ih (fun d hd => h d (List.mem_cons.mpr (Or.inr hd)))
    have he := h e (List.mem_cons.mpr (Or.inl rfl))
    have hy : force s p z ≠ e.2 := by rw [ht]; exact he.2
    change step (force s p) e.1 e.2 z = p z
    rw [step_keeps (force s p) he.1 hy, ht]

/-- In particular a disjoint prescribed cycle present before forcing is still present. -/
theorem force_disjoint (s t : List (α × α)) (p : Equiv.Perm α) (ht : Fits t p)
    (h : ∀ d ∈ t, ∀ e ∈ s, d.1 ≠ e.1 ∧ d.2 ≠ e.2) : Fits t (force s p) := by
  intro d hd
  refine (force_keeps s p d.1 ?_).trans (ht d hd)
  intro e he
  rw [ht d hd]
  exact h d hd e he

private theorem step_relabel (p σ : Equiv.Perm α) (x y : α) (hσ : σ y = y) :
    step (p.trans σ) x y = (step p x y).trans σ := by
  have h : (p.trans σ).symm y = p.symm y := by
    change p.symm (σ.symm y) = p.symm y
    rw [show σ.symm y = y from σ.symm_apply_eq.mpr hσ.symm]
  apply Equiv.ext
  intro z
  change σ (p (Equiv.swap x ((p.trans σ).symm y) z)) =
    σ (p (Equiv.swap x (p.symm y) z))
  rw [h]

theorem force_relabel (s : List (α × α)) (p σ : Equiv.Perm α)
    (hσ : ∀ e ∈ s, σ e.2 = e.2) :
    force s (p.trans σ) = (force s p).trans σ := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    have ht : force s (p.trans σ) = (force s p).trans σ :=
      ih (fun d hd => hσ d (List.mem_cons.mpr (Or.inr hd)))
    change step (force s (p.trans σ)) e.1 e.2 = (step (force s p) e.1 e.2).trans σ
    rw [ht, step_relabel (force s p) σ e.1 e.2 (hσ e (List.mem_cons.mpr (Or.inl rfl)))]

variable [Fintype α]

def completions (s : List (α × α)) : Finset (Equiv.Perm α) :=
  eventSet univ (Fits s)

theorem mem_completions {s : List (α × α)} {p : Equiv.Perm α} :
    p ∈ completions s ↔ Fits s p := by
  simp only [completions, mem_eventSet, mem_univ, true_and]

/-- Relabelling the free outputs carries one fibre bijectively to any other. -/
theorem card_fiber_eq (s : List (α × α)) (u v : Equiv.Perm α)
    (hu : Fits s u) (hv : Fits s v) :
    (univ.filter (fun p => force s p = u)).card =
      (univ.filter (fun p => force s p = v)).card := by
  let σ := u.symm.trans v
  have hσ (e : α × α) (he : e ∈ s) : σ e.2 = e.2 := by
    change v (u.symm e.2) = e.2
    have h : u.symm e.2 = e.1 := u.symm_apply_eq.mpr (hu e he).symm
    rw [h, hv e he]
  let E : Equiv.Perm (Equiv.Perm α) :=
    ⟨fun p => p.trans σ, fun p => p.trans σ.symm,
      by intro p; apply Equiv.ext; intro x; simp,
      by intro p; apply Equiv.ext; intro x; simp⟩
  have huv : E u = v := by
    apply Equiv.ext
    intro x
    change v (u.symm (u x)) = v x
    rw [Equiv.symm_apply_apply]
  have hf (p : Equiv.Perm α) : force s (E p) = v ↔ force s p = u := by
    have h : force s (E p) = E (force s p) := force_relabel s p σ hσ
    rw [h, ← huv]
    exact E.injective.eq_iff
  refine card_bij (fun p _ => E p) ?_ ?_ ?_
  · exact fun p hp => mem_filter.mpr ⟨mem_univ _, (hf p).mpr (mem_filter.mp hp).2⟩
  · exact fun _ _ _ _ h => E.injective h
  · intro q hq
    obtain ⟨p, rfl⟩ := E.surjective q
    exact ⟨p, mem_filter.mpr ⟨mem_univ _, (hf p).mp (mem_filter.mp hq).2⟩, rfl⟩

private theorem sum_force (s : List (α × α)) (hs : Consistent s)
    (u : Equiv.Perm α) (hu : Fits s u) (f : Equiv.Perm α → ℝ) :
    (∑ p, f (force s p)) =
      ((univ.filter (fun p => force s p = u)).card : ℝ) * ∑ v ∈ completions s, f v := by
  have h (p : Equiv.Perm α) : f (force s p) =
      ∑ v ∈ completions s, if force s p = v then f v else 0 := by
    have hp : force s p ∈ completions s := mem_completions.mpr (force_fits s hs p)
    rw [sum_eq_single_of_mem _ hp]
    · simp
    · intro v _ hne
      exact if_neg (Ne.symm hne)
  simp_rw [h]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, card_fiber_eq s v u (mem_completions.mp hv) hu]

theorem completions_pos (s : List (α × α)) (hs : Consistent s) :
    0 < ((completions s).card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr
    ⟨force s (Equiv.refl _), mem_completions.mpr (force_fits s hs (Equiv.refl _))⟩)

/-- For every real observable, the pushforward of the uniform law is its
conditional law given the entire list of prescribed pairs. -/
theorem uniform (s : List (α × α)) (hs : Consistent s) (f : Equiv.Perm α → ℝ) :
    (∑ p, f (force s p)) / (Fintype.card (Equiv.Perm α) : ℝ) =
      (∑ v ∈ completions s, f v) / ((completions s).card : ℝ) := by
  let u := force s (Equiv.refl _)
  have hu : Fits s u := force_fits s hs (Equiv.refl _)
  have hc : 0 < (Fintype.card (Equiv.Perm α) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩)
  have h := sum_force s hs u hu (fun _ => 1)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  rw [div_eq_div_iff hc.ne' (completions_pos s hs).ne', sum_force s hs u hu f, h]
  ring

/-- The indicator identity used in the death term of the Poisson approximation.
An inconsistent prescription has probability zero. -/
theorem size_bias (s : List (α × α)) (f : Equiv.Perm α → ℝ) :
    (∑ p, if Fits s p then f p else 0) / (Fintype.card (Equiv.Perm α) : ℝ) =
      ((completions s).card : ℝ) / (Fintype.card (Equiv.Perm α) : ℝ) *
      ((∑ p, f (force s p)) / (Fintype.card (Equiv.Perm α) : ℝ)) := by
  rw [← sum_filter]
  change (∑ p ∈ completions s, f p) / (Fintype.card (Equiv.Perm α) : ℝ) = _
  by_cases hs : Consistent s
  · have h := (eq_div_iff (completions_pos s hs).ne').mp (uniform s hs f)
    rw [← h]
    ring
  · have h : completions s = ∅ := by
      ext p
      have hp : ¬ Fits s p := fun hfit => hs (consistent_of_fits hfit)
      simp [mem_completions, hp]
    simp [h]

/-- Specialization to the bipartite pairing model before imposing simplicity. -/
theorem pairing_size_bias {n r : ℕ} (s : List ((Fin n × Fin r) × (Fin n × Fin r)))
    (f : Pairing n r → ℝ) :
    (∑ p : Pairing n r, if Fits s p then f p else 0) / (Fintype.card (Pairing n r) : ℝ) =
      pairingFraction n r (Fits s) *
      ((∑ p : Pairing n r, f (force s p)) / (Fintype.card (Pairing n r) : ℝ)) :=
  size_bias s f

end Virial.RandomMatching.Forcing
