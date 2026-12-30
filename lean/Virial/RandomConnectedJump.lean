import Virial.RandomConnectedTranscript

/-!
# Finite reduction of the squared signed cycle jump

Average over the random transcript with its true mass. The two sides
share all unqueried edges. No independence of the two completions is used.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}

variable {w p : Pairing n r} {s : EdgeSet n r}

/-- The count of cycles using at least one queried source slot. -/
def touching (U : EdgeSet n r) (j : Fin m) (p : Pairing n r) : ℝ :=
  ((circuits p (lengthOf j)).filter fun t => ¬ Disjoint U t).card

theorem jump_local (w p : Pairing n r) (s : EdgeSet n r) (i j : Fin m) :
    jump i j (word w s) p =
    touching (queried w s p) j (force (word w s) p) -
      (if j = i then 1 else 0) - touching (queried w s p) j p := by
  let U := queried w s p
  let z := force (word w s) p
  have he : (circuits p (lengthOf j)).filter (Disjoint U) =
      (circuits z (lengthOf j)).filter (Disjoint U) := by
    ext t
    rw [mem_filter,mem_filter]
    by_cases ht : Disjoint U t
    · have hd (x) (hx : x ∈ t) : z x = p x :=
        untouched w p s x (fun hu => disjoint_left.mp ht hu hx)
      rw [local_circuit n r (lengthOf j) t z p hd]
    · simp [ht]
  have split (q : Pairing n r) :
      (Lift.counts q m j : ℝ) =
      (((circuits q (lengthOf j)).filter (Disjoint U)).card : ℝ) + touching U j q := by
    have h : ((circuits q (lengthOf j)).filter (Disjoint U)).card +
        ((circuits q (lengthOf j)).filter fun t => ¬ Disjoint U t).card =
        Lift.counts q m j := card_filter_add_card_filter_not _
    unfold touching
    exact_mod_cast h.symm
  unfold jump
  rw [split,split,he]
  unfold z U
  ring

def refreshed (P : Law (Pairing n r)) (a : Prescription n r) (f : Pairing n r → ℝ) :=
  expectation P (fun q => f (force a q))

/-- A second query, conditional on precisely the recorded pairs, preserves
the unconditional law. The observation being averaged is arbitrary. -/
theorem transcript_tower (hP : Blocks P A) (w : Pairing n r) (s : EdgeSet n r)
    (f : Pairing n r → ℝ) :
    expectation P (fun p => refreshed P (recordPairs w s p) f) = expectation P f := by
  let R := recordPairs w s
  let B := univ.image R
  have hf (a) (ha : a ∈ B) (q : Pairing n r) : Fits a q ↔ R q = a := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp ha
    exact record_fiber w p q s
  have parts (g : Pairing n r → ℝ) : expectation P g =
      ∑ a ∈ B, expectation P (fun q => if Fits a q then g q else 0) := by
    unfold expectation
    rw [sum_comm (s := B)]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_eq_single_of_mem (R q) (mem_image_of_mem _ (mem_univ q))]
    · simp only [if_pos (show Fits (R q) q from word_self _ _)]
    · intro a ha hne
      simp only [if_neg (fun h => hne ((hf a ha q).mp h).symm),mul_zero]
  rw [parts,parts f]
  refine sum_congr rfl fun a ha => ?_
  rw [force_condition hP a f]
  unfold prob refreshed expectation
  rw [sum_mul]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : Fits a q
  · have hq : recordPairs w s q = a := (hf a ha q).mp h
    simp only [if_pos h,hq,mul_one]
  · simp [h]

def rewiredPairs (w : Pairing n r) (s : EdgeSet n r) (p : Pairing n r) :=
  word (force (word w s) p) (queried w s p)

theorem transport_probability (hP : Blocks P A) (hp : 0 < P.mass p)
    (ha : 0 < prob P (word w s)) :
    prob P (recordPairs w s p) = prob P (rewiredPairs w s p) :=
  transcript_transport hP hp ha (fun _ => 1)

theorem prob_record_pos (hp : 0 < P.mass p) (w : Pairing n r) (s : EdgeSet n r) :
    0 < prob P (recordPairs w s p) := by
  unfold prob expectation
  refine lt_of_lt_of_le ?_ (single_le_sum (fun q _ => mul_nonneg (P.nonneg q)
    (show 0 ≤ (if Fits (recordPairs w s p) q then (1:ℝ) else 0) by split <;> norm_num))
    (mem_univ p))
  simpa only [if_pos (show Fits (recordPairs w s p) p from word_self _ _),mul_one] using hp

theorem refresh_transport (hP : Blocks P A) (hp : 0 < P.mass p)
    (ha : 0 < prob P (word w s)) (f : Pairing n r → ℝ) :
    refreshed P (recordPairs w s p) (fun q => f (force (word w s) q)) =
    refreshed P (rewiredPairs w s p) f := by
  apply mul_left_cancel₀ (prob_record_pos hp w s).ne'
  conv_rhs => rw [transport_probability hP hp ha]
  unfold refreshed
  rw [← force_condition hP (recordPairs w s p) (fun q => f (force (word w s) q)),
    ← force_condition hP (rewiredPairs w s p) f]
  exact transcript_transport hP hp ha f

def squareCost (P : Law (Pairing n r)) (a : Prescription n r) (U : EdgeSet n r)
    (j : Fin m) (center : ℝ) :=
  refreshed P a (fun q => (touching U j q - center)^2)

private theorem local_square (a b c d : ℝ) :
    (b - d - a)^2 ≤ 2*((a-c)^2 + (b-(c+d))^2) := by
  nlinarith only [sq_nonneg (a - c + (b - (c + d)))]

/-- One centre, shared on the two residual completions after subtracting
the forced copy. It can depend on the transcript. -/
theorem local_second (hP : Blocks P A) (hp : 0 < P.mass p)
    (ha : 0 < prob P (word w s)) (i j : Fin m) (c : ℝ) :
    refreshed P (recordPairs w s p) (fun q => jump i j (word w s) q ^ 2) ≤
    2 * (squareCost P (recordPairs w s p) (queried w s p) j c +
      squareCost P (rewiredPairs w s p) (queried w s p) j
        (c + if j = i then 1 else 0)) := by
  unfold squareCost
  rw [← refresh_transport hP hp ha]
  unfold refreshed expectation
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun q _ => ?_
  let z := force (recordPairs w s p) q
  have hfit : Fits (recordPairs w s p) z :=
    force_fits _ (consistent_of_fits (word_self _ _)) q
  have he : queried w s z = queried w s p := by
    have ht : ∀ y ∈ s.image w, z.symm y = p.symm y := by
      intro y hy
      apply z.injective
      have hm : p.symm y ∈ queried w s p := mem_union_right _ (mem_image_of_mem _ hy)
      rw [z.apply_symm_apply, (word_fits_iff _ _ _).mp hfit _ hm, p.apply_symm_apply]
    unfold queried
    rw [image_congr ht]
  change P.mass q * (jump i j (word w s) z)^2 ≤ _
  rw [jump_local, he, ← mul_add, mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (P.nonneg q)
  exact local_square _ _ _ _

/-- Unconditional finite inequality on the typed graph law. -/
theorem jump_second (hP : Blocks P A) (ha : 0 < prob P (word w s)) (i j : Fin m)
    (c : Pairing n r → ℝ) :
    expectation P (fun q => jump i j (word w s) q ^ 2) ≤
    expectation P (fun p => 2 *
      (squareCost P (recordPairs w s p) (queried w s p) j (c p) +
       squareCost P (rewiredPairs w s p) (queried w s p) j
         (c p + if j = i then 1 else 0))) := by
  rw [← transcript_tower hP w s (fun q => jump i j (word w s) q ^ 2)]
  refine sum_le_sum fun p _ => ?_
  rcases (P.nonneg p).eq_or_lt with hz|hp
  · simp only [← hz,zero_mul,le_refl]
  · exact mul_le_mul_of_nonneg_left (local_second hP hp ha i j (c p)) hp.le

end Virial.RandomMatching.Connected
