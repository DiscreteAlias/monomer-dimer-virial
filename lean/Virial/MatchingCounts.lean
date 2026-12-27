import Virial.Matching
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Coeff

/-! Unordered fixed-size matchings and their ordinary generating
polynomial. Read vertex deletion directly from the proved identity for Z. -/
noncomputable section
namespace Virial.Dimer
open Finset Polynomial

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- Number of matchings of exactly i edges on the indicated vertex set. -/
def count (s : Finset V) (i : ℕ) : ℕ :=
  ((matchings G s).filter (fun m => m.card = i)).card

theorem count_pos {s : Finset V} {i : ℕ} :
    0 < count G s i ↔ ∃ m ∈ matchings G s, m.card = i := by
  simp [count, Finset.card_pos, Finset.Nonempty]

theorem count_zero (s : Finset V) : count G s 0 = 1 := by
  have h : (matchings G s).filter (fun m => m.card = 0) = {∅} := by
    ext m
    simp only [mem_filter, card_eq_zero, mem_singleton]
    exact ⟨And.right, by rintro rfl; exact ⟨empty_mem_matchings,rfl⟩⟩
  rw [count,h,card_singleton]

theorem twice_le {s : Finset V} {m : Finset (Finset V)} (hm : m ∈ matchings G s) :
    2 * m.card ≤ s.card := by
  rw [← covered_card G hm]
  apply card_le_card
  intro x hx
  obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx
  exact (mem_matchings.mp hm).sub e he hxe

theorem count_le_vertices {s : Finset V} {i : ℕ} (h : 0 < count G s i) : i ≤ s.card := by
  obtain ⟨m,hm,rfl⟩ := (count_pos G).mp h
  have := twice_le G hm
  omega

/-- A smaller submatching leaves some vertex available for deletion.
This handles the support issue in the interlacing argument. -/
theorem spare {s : Finset V} {i j : ℕ} (h : 0 < count G s (i+1)) (hj : j ≤ i) :
    ∃ x ∈ s, 0 < count G (s.erase x) j := by
  obtain ⟨m,hm,he⟩ := (count_pos G).mp h
  have hl := twice_le G hm
  obtain ⟨a,ha,haj⟩ := exists_subset_card_eq (s:=m) (n:=j) (by omega)
  have hsub := mem_matchings.mp hm
  have hav : a ∈ matchings G s := mem_matchings.mpr
    ⟨fun e ha' => hsub.sub e (ha ha'),fun e ha' => hsub.edge e (ha ha'),
      fun _ h₁ _ h₂ hne => hsub.disj (ha h₁) (ha h₂) hne⟩
  have hn : ¬ s ⊆ a.biUnion id := by
    intro hs
    have hc := card_le_card hs
    rw [covered_card G hav] at hc
    omega
  obtain ⟨x,hx,hxa⟩ := not_subset.mp hn
  exact ⟨x,hx,(count_pos G).mpr ⟨a,mem_matchings_erase.mpr ⟨hav,hxa⟩,haj⟩⟩

theorem Z_by_size (s : Finset V) (t : ℝ) :
    Z G s t = ∑ i ∈ range (s.card+1), (count G s i : ℝ) * t^i := by
  have hr : ∀ m ∈ matchings G s, m.card ∈ range (s.card+1) := by
    intro m hm
    have := twice_le G hm
    rw [mem_range]
    omega
  simpa only [sum_const,nsmul_eq_mul,count,Z] using
    (sum_fiberwise_of_maps_to' (g:=fun m : Finset (Finset V) => m.card) hr
      (fun i => t^i)).symm

private def gen (s : Finset V) : Polynomial ℝ :=
  ∑ m ∈ matchings G s, X ^ m.card

private theorem gen_eval (s : Finset V) (t : ℝ) :
    (gen G s).eval t = Z G s t := by
  simp [gen,eval_finset_sum,Z]

private theorem gen_coeff (s : Finset V) (i : ℕ) :
    (gen G s).coeff i = (count G s i : ℝ) := by
  rw [gen, finset_sum_coeff]
  simp_rw [coeff_X_pow, eq_comm (a:=i)]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

theorem count_rec [G.LocallyFinite] (s : Finset V) (x : V) (hx : x ∈ s) (i : ℕ) :
    count G s (i+1) = count G (s.erase x) (i+1) +
      ∑ y ∈ (G.neighborFinset x).filter (fun y => y ∈ s), count G ((s.erase x).erase y) i := by
  have he : gen G s = gen G (s.erase x) +
      X * ∑ y ∈ (G.neighborFinset x).filter (fun y => y ∈ s), gen G ((s.erase x).erase y) := by
    apply Polynomial.funext
    intro t
    simp only [eval_add,eval_mul,eval_X,eval_finset_sum,gen_eval]
    exact Z_rec G s x hx t
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff (i+1)) he
  simp only [coeff_add,coeff_X_mul,finset_sum_coeff,gen_coeff] at hc
  exact_mod_cast hc

end Virial.Dimer
