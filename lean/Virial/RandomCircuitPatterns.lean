import Virial.RandomPoissonTransfer
import Virial.RandomPositivity

/-!
# Prescriptions for actual circuits

Ordering the left stubs once for each support prevents factors from
orientations or roots. All completions of a prescription have the same
circuit on that support. Summing its occurrence indicator therefore counts
one per observed circuit in every pairing, even with parallel edges.
-/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Stein
open Forcing

variable {n r m : ℕ}

def word (p : Pairing n r) (s : EdgeSet n r) : Prescription n r :=
  s.toList.map fun x => (x,p x)

theorem word_fits_iff (p q : Pairing n r) (s : EdgeSet n r) :
    Fits (word p s) q ↔ ∀ x ∈ s, q x = p x := by
  constructor
  · intro h x hx
    exact h (x,p x) (List.mem_map.mpr ⟨x,mem_toList.mpr hx,rfl⟩)
  · intro h d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    exact h x (mem_toList.mp hx)

theorem word_self (p : Pairing n r) (s : EdgeSet n r) : Fits (word p s) p :=
  (word_fits_iff p p s).mpr (fun _ _ => rfl)

theorem word_eq_of_fits {p q : Pairing n r} {s : EdgeSet n r} (h : Fits (word p s) q) :
    word p s = word q s := by
  unfold word
  exact List.map_congr_left (fun x hx => Prod.ext rfl
    ((word_fits_iff p q s).mp h x (mem_toList.mp hx)).symm)

theorem word_injective (p : Pairing n r) : Function.Injective (word p) := by
  intro s t h
  have hh := congrArg (fun l : Prescription n r => (l.map Prod.fst).toFinset) h
  simpa [word,List.map_map,Function.comp_def] using hh

def circuitPatterns (n r m : ℕ) : Patterns n r (Fin (m+1)) :=
  fun i => univ.biUnion fun p : Pairing n r => (circuits p i.val).image (word p)

theorem mem_circuitPatterns {i : Fin (m+1)} {u : Prescription n r} :
    u ∈ circuitPatterns n r m i ↔
      ∃ p : Pairing n r, ∃ s ∈ circuits p i.val, word p s = u := by
  simp [circuitPatterns]

theorem realized_patterns (p : Pairing n r) (i : Fin (m+1)) :
    (circuitPatterns n r m i).filter (fun u => Fits u p) =
      (circuits p i.val).image (word p) := by
  ext u
  constructor
  · intro hu
    obtain ⟨h,hfit⟩ := mem_filter.mp hu
    obtain ⟨q,s,hs,rfl⟩ := mem_circuitPatterns.mp h
    have he := (word_fits_iff q p s).mp hfit
    exact mem_image.mpr ⟨s,(local_circuit n r i.val s p q he).mpr hs,
      (word_eq_of_fits hfit).symm⟩
  · intro hu
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
    exact mem_filter.mpr ⟨mem_circuitPatterns.mpr ⟨p,s,hs,rfl⟩, word_self p s⟩

theorem circuitPatterns_counts (m : ℕ) (p : Pairing n r) :
    counts (circuitPatterns n r m) p = Inventory.observed m p := by
  funext i
  unfold counts
  rw [← sum_filter,realized_patterns,sum_const,smul_eq_mul,mul_one,
    card_image_of_injective _ (word_injective p)]
  rfl

theorem circuitPatterns_mean (n r : ℕ) (i : Fin (m+1)) :
    means (circuitPatterns n r m) i = cMean n r i.val := by
  rw [← count_mean]
  simp only [circuitPatterns_counts]
  rfl

theorem circuit_size_bias (i : Fin (m+1)) (g : Pairing n r → ℝ) :
    pairAvg (fun p => circuitCount p i.val * g p) =
      ∑ u ∈ circuitPatterns n r m i, pairingFraction n r (Fits u) *
        pairAvg (fun p => g (force u p)) := by
  have h := count_size_bias (circuitPatterns n r m) i g
  simp only [circuitPatterns_counts] at h
  exact h

theorem forced_circuit {p : Pairing n r} {s : EdgeSet n r} {i : ℕ}
    (hs : s ∈ circuits p i) (q : Pairing n r) : s ∈ circuits (force (word p s) q) i := by
  have hf := force_fits _ (consistent_of_fits (word_self p s)) q
  exact (local_circuit n r i s _ p ((word_fits_iff _ _ _).mp hf)).mpr hs

theorem forced_survives {p q : Pairing n r} {s t : EdgeSet n r} {k : ℕ}
    (ht : t ∈ circuits q k) (hi : Disjoint s t) (ho : Disjoint (s.image p) (t.image q)) :
    t ∈ circuits (force (word p s) q) k := by
  refine (local_circuit n r k t _ q ?_).mpr ht
  intro x hx
  apply force_keeps
  intro d hd
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hd
  have hh := mem_toList.mp hy
  exact ⟨fun he => disjoint_left.mp hi (by rw [he]; exact hh) hx,
    fun he => disjoint_left.mp ho (by rw [he]; exact mem_image_of_mem p hh)
      (mem_image_of_mem q hx)⟩

end Virial.RandomMatching.Stein
