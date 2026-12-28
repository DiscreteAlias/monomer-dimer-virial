import Virial.RandomCircuitPatterns

/-! The occurrence probability of a prescribed circuit is the reciprocal
of the falling factorial, independently of the order chosen for its edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Stein
open Forcing
variable {n r m : ℕ}

theorem word_completions (p : Pairing n r) (s : EdgeSet n r) :
    (eventSet univ (Fits (word p s))).card = (n*r-s.card).factorial := by
  have he : (eventSet univ (Fits (word p s))).card = (permsOfFinset sᶜ).card := by
    apply card_bij (fun q _ => q.trans p.symm)
    · intro q hq
      have h := (word_fits_iff _ _ _).mp (mem_eventSet.mp hq).2
      apply mem_perms_of_finset_iff.mpr
      intro x hx
      apply mem_compl.mpr
      intro hxs
      apply hx
      exact (congrArg p.symm (h x hxs)).trans (p.symm_apply_apply _)
    · intro q _ u _ he
      exact Equiv.ext (fun x => p.symm.injective (Equiv.ext_iff.mp he x))
    · intro σ hσ
      refine ⟨σ.trans p,mem_eventSet.mpr ⟨mem_univ _,(word_fits_iff _ _ _).mpr ?_⟩,?_⟩
      · intro x hx
        have h : σ x = x := by
          by_contra hh
          exact (mem_compl.mp (mem_perms_of_finset_iff.mp hσ hh)) hx
        exact congrArg p h
      · exact Equiv.ext (fun x => p.symm_apply_apply _)
  rw [he,card_perms_of_finset,card_compl,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

theorem word_probability_mul (p : Pairing n r) (s : EdgeSet n r) :
    pairingFraction n r (Fits (word p s)) * (n*r).descFactorial s.card = 1 := by
  have h : s.card ≤ n*r := by simpa using card_le_univ s
  have hcard : Fintype.card (Pairing n r) = (n*r).factorial := by
    change Fintype.card (Equiv.Perm (Fin n × Fin r)) = _
    rw [Fintype.card_perm,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  rw [pairingFraction,word_completions,hcard,div_mul_eq_mul_div,← Nat.cast_mul,
    Nat.factorial_mul_descFactorial h,div_self]
  exact (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'

theorem cMean_patterns_mul (n r : ℕ) (i : Fin (m+1)) :
    cMean n r i.val * (n*r).descFactorial i.val = (circuitPatterns n r m i).card := by
  rw [← circuitPatterns_mean n r i, means,sum_mul]
  calc
    _ = ∑ _w ∈ circuitPatterns n r m i, (1:ℝ) := by
      refine sum_congr rfl fun w hw => ?_
      obtain ⟨p,s,hs,he⟩ := mem_circuitPatterns.mp hw
      rw [← he,← (mem_circuits.mp hs).1]
      exact word_probability_mul p s
    _ = _ := by simp

end Virial.RandomMatching.Stein
