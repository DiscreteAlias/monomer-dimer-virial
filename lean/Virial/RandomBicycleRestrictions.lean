import Virial.RandomBicycleExposure
import Virial.RandomBicyclePairs

/-!
# Restricting the actual moment sums to labelled prescriptions

Pick one extension of each partial injection. Both the support
condition and all the internal cycle factors are local, so the
choice of extension has no effect on the signed summand.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle
open Inverse.Estimation Inverse.Lift Stein Forcing

variable {n d : ℕ} {p q : Pairing n d} {s : EdgeSet n d}

def representative (s : EdgeSet n d) (w : Prescription n d) : Pairing n d :=
  if h : ∃ p, word p s = w then h.choose else Equiv.refl _

def reps (s : EdgeSet n d) : Finset (Pairing n d) :=
  univ.image fun p => representative s (word p s)

theorem represents (s : EdgeSet n d) (p : Pairing n d) :
    word (representative s (word p s)) s = word p s := by
  have h : ∃ q, word q s = word p s := ⟨p,rfl⟩
  rw [representative,dif_pos h]
  exact h.choose_spec

theorem restrict_expectation (P : Law (Pairing n d)) {f : Pairing n d → ℝ}
    (hf : Reads s f) :
    expectation P f = ∑ q ∈ reps s, Inverse.Lift.weight P q s * f q := by
  unfold Inverse.Lift.weight prob expectation
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have hm : representative s (word p s) ∈ reps s := mem_image_of_mem _ (mem_univ p)
  rw [sum_eq_single_of_mem _ hm]
  · have he : Fits (word (representative s (word p s)) s) p := by
      rw [represents]
      exact word_self _ _
    have h := hf p _ ((word_fits_iff _ _ _).mp he)
    simp only [if_pos he,mul_one,h]
  · intro q hq hne
    have he : ¬ Fits (word q s) p := by
      intro h
      obtain ⟨a,_,rfl⟩ := mem_image.mp hq
      have h' := word_eq_of_fits h
      rw [represents] at h'
      exact hne (congrArg (representative s) h')
    simp [he]

theorem same_vertices (he : ∀ x ∈ s, p x = q x) :
    vertices p s = vertices q s := by rw [vertices,vertices,image_congr he]

theorem same_support (he : ∀ x ∈ s, p x = q x) :
    Support p s ↔ Support q s := by
  have transfer : ∀ a b : Pairing n d, (∀ x ∈ s, a x = b x) → Support a s → Support b s := by
    intro a b h hs
    refine ⟨?_,?_,?_⟩
    · rw [ClosedRows,← image_congr h]
      exact hs.closed
    · rw [← same_vertices h]
      exact hs.size
    · intro t ht hn hne
      rw [← same_vertices (show ∀ x ∈ t, a x = b x from fun x hx => h x (ht hx)),
        ← same_vertices (show ∀ x ∈ s \ t, a x = b x from fun x hx => h x (mem_sdiff.mp hx).1)]
      exact hs.connected t ht hn hne
  exact ⟨transfer p q he,transfer q p fun x hx => (he x hx).symm⟩

theorem same_inside (he : ∀ x ∈ s, p x = q x) :
    inside p s = inside q s := by
  ext c
  rw [mem_inside,mem_inside]
  refine and_congr_right fun h => ?_
  have H := local_circuit n d c.card c p q (fun x hx => he x (h hx))
  simpa [mem_circuits] using H

theorem same_weight (he : ∀ x ∈ s, p x = q x) (t : ℕ) :
    weight t p s = weight t q s := by rw [weight,weight,same_inside he]

def criticalTerm (t : ℕ) (z : Pair n d) (p : Pairing n d) :=
  if z ∈ selected t p (critical p) then weight t p z.1 * weight t p z.2 else 0

theorem critical_reads (t : ℕ) (z : Pair n d) :
    Reads (z.1 ∪ z.2) (criticalTerm t z) := by
  intro p q h
  have hl : ∀ x ∈ z.1, p x = q x := fun x hx => h _ (mem_union_left _ hx)
  have hr : ∀ x ∈ z.2, p x = q x := fun x hx => h _ (mem_union_right _ hx)
  simp only [criticalTerm,selected,mem_filter,mem_product,mem_family,critical,
    same_vertices hl,same_vertices hr,same_vertices h,same_support hl,same_support hr,
    same_weight hl,same_weight hr]

theorem critical_restriction (P : Law (Pairing n d)) (t : ℕ) :
    expectation P (fun p => cross t p (critical p)) =
    ∑ z : Pair n d, ∑ q ∈ reps (z.1 ∪ z.2),
      Inverse.Lift.weight P q (z.1 ∪ z.2) * criticalTerm t z q := by
  have he (p : Pairing n d) : cross t p (critical p) = ∑ z : Pair n d, criticalTerm t z p := by
    unfold criticalTerm
    rw [← sum_filter,show univ.filter (fun z => z ∈ selected t p (critical p)) =
      selected t p (critical p) by ext z; simp]
    rfl
  simp only [expectation,he,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => restrict_expectation P (critical_reads t z)

end Virial.RandomMatching.Bicycle
