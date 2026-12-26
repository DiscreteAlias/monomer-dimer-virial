import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite matching partition function

An edge is its unordered pair of endpoints. We sum over pairwise disjoint
families of these pairs in a finite vertex set. Deletion follows by inserting
one edge. Counting the uncovered vertices of each matching gives the
logarithmic derivative of the partition function.
-/

noncomputable section
namespace Virial.Dimer

open Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- A matching in the subgraph induced by `s`. Isolated vertices are allowed. -/
structure IsMatching (s : Finset V) (m : Finset (Finset V)) : Prop where
  sub : ∀ e ∈ m, e ⊆ s
  edge : ∀ e ∈ m, ∃ x y, G.Adj x y ∧ e = {x, y}
  disj : (m : Set (Finset V)).PairwiseDisjoint id

open scoped Classical in
/-- All matchings on `s`, with no choice of orientation or edge ordering. -/
def matchings (s : Finset V) : Finset (Finset (Finset V)) :=
  s.powerset.powerset.filter (IsMatching G s)

/-- Each dimer contributes one factor of the activity. -/
def Z (s : Finset V) (t : ℝ) : ℝ :=
  ∑ m ∈ matchings G s, t ^ m.card

/-- The fraction of partition weight leaving `x` unmatched. -/
def vacancy (s : Finset V) (x : V) (t : ℝ) : ℝ :=
  Z G (s.erase x) t / Z G s t

section
variable {G} {s : Finset V} {m : Finset (Finset V)} {x y : V}

theorem mem_matchings : m ∈ matchings G s ↔ IsMatching G s m := by
  classical
  rw [matchings, mem_filter]
  exact ⟨And.right, fun h => ⟨mem_powerset.mpr (fun e he =>
    mem_powerset.mpr (h.sub e he)), h⟩⟩

theorem empty_mem_matchings : ∅ ∈ matchings G s := by
  rw [mem_matchings]
  constructor
  · simp
  · simp
  · intro e he
    exact False.elim (notMem_empty e he)

/-- The matchings that survive deleting a vertex are exactly those that miss it. -/
theorem mem_matchings_erase :
    m ∈ matchings G (s.erase x) ↔ m ∈ matchings G s ∧ x ∉ m.biUnion id := by
  rw [mem_matchings, mem_matchings]
  constructor
  · intro h
    refine ⟨⟨fun e he => (subset_erase.mp (h.sub e he)).1, h.edge, h.disj⟩, ?_⟩
    intro hx
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
    exact (subset_erase.mp (h.sub e he)).2 hxe
  · rintro ⟨h, hx⟩
    refine ⟨fun e he => subset_erase.mpr ⟨h.sub e he, ?_⟩, h.edge, h.disj⟩
    exact fun hxe => hx (mem_biUnion.mpr ⟨e, he, hxe⟩)

private theorem without_edge (hm : m ∈ matchings G ((s.erase x).erase y)) :
    ({x, y} : Finset V) ∉ m := by
  have hx := (mem_matchings_erase.mp (mem_matchings_erase.mp hm).1).2
  exact fun h => hx (mem_biUnion.mpr ⟨{x, y}, h, mem_insert_self _ _⟩)

private theorem add_edge (hx : x ∈ s) (hy : y ∈ s) (hxy : G.Adj x y)
    (hm : m ∈ matchings G ((s.erase x).erase y)) :
    insert {x, y} m ∈ matchings G s := by
  obtain ⟨hm', hny⟩ := mem_matchings_erase.mp hm
  obtain ⟨hm'', hnx⟩ := mem_matchings_erase.mp hm'
  have h := mem_matchings.mp hm''
  have hd : ∀ e ∈ m, Disjoint ({x, y} : Finset V) e := by
    intro e he
    refine disjoint_left.mpr ?_
    intro z hz hze
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hnx (mem_biUnion.mpr ⟨e, he, hze⟩)
    · exact hny (mem_biUnion.mpr ⟨e, he, hze⟩)
  rw [mem_matchings]
  constructor
  · intro e he
    rcases mem_insert.mp he with rfl | he
    · exact insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
    · exact h.sub e he
  · intro e he
    rcases mem_insert.mp he with rfl | he
    · exact ⟨x, y, hxy, rfl⟩
    · exact h.edge e he
  · intro e he f hf hne
    rcases mem_insert.mp he with rfl | he <;> rcases mem_insert.mp hf with rfl | hf
    · exact False.elim (hne rfl)
    · exact hd f hf
    · exact (hd e he).symm
    · exact h.disj he hf hne

private theorem remove_edge (hm : m ∈ matchings G s) (hp : ({x, y} : Finset V) ∈ m) :
    m.erase {x, y} ∈ matchings G ((s.erase x).erase y) := by
  have h := mem_matchings.mp hm
  have hmiss : ∀ z ∈ ({x, y} : Finset V), z ∉ (m.erase {x, y}).biUnion id := by
    intro z hz hz'
    obtain ⟨e, he, hze⟩ := mem_biUnion.mp hz'
    obtain ⟨hne, hem⟩ := mem_erase.mp he
    exact disjoint_left.mp (h.disj hem hp hne) hze hz
  rw [mem_matchings_erase, mem_matchings_erase, mem_matchings]
  refine ⟨⟨?_, hmiss x (by simp)⟩, hmiss y (by simp)⟩
  have hsub : m.erase {x, y} ⊆ m := erase_subset _ _
  exact ⟨fun e he => h.sub e (hsub he), fun e he => h.edge e (hsub he),
    fun _ he _ hf hne => h.disj (hsub he) (hsub hf) hne⟩

/-- Inserting a specified edge is a weight-preserving bijection after extracting
the activity of the newly inserted edge. -/
private theorem edge_weight (hx : x ∈ s) (hy : y ∈ s) (hxy : G.Adj x y) (t : ℝ) :
    t * Z G ((s.erase x).erase y) t =
      ∑ m ∈ matchings G s, if ({x, y} : Finset V) ∈ m then t ^ m.card else 0 := by
  rw [Z, mul_sum, ← sum_filter]
  refine sum_bij' (fun m _ => insert {x, y} m) (fun m _ => m.erase {x, y}) ?_ ?_ ?_ ?_ ?_
  · exact fun m hm => mem_filter.mpr ⟨add_edge hx hy hxy hm, mem_insert_self _ _⟩
  · exact fun m hm => remove_edge (mem_filter.mp hm).1 (mem_filter.mp hm).2
  · exact fun m hm => erase_insert (without_edge hm)
  · exact fun m hm => insert_erase (mem_filter.mp hm).2
  · intro m hm
    rw [card_insert_of_notMem (without_edge hm), pow_succ, mul_comm]

private theorem get_partner (hm : m ∈ matchings G s) (hx : x ∈ m.biUnion id) :
    ∃ y ∈ s, G.Adj x y ∧ ({x, y} : Finset V) ∈ m := by
  have h := mem_matchings.mp hm
  obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
  obtain ⟨a, b, hab, rfl⟩ := h.edge e he
  change x ∈ ({a, b} : Finset V) at hxe
  simp only [mem_insert, mem_singleton] at hxe
  rcases hxe with hxe | hxe <;> subst x
  · exact ⟨b, h.sub _ he (by simp), hab, he⟩
  · exact ⟨a, h.sub _ he (by simp), hab.symm, by rw [pair_comm]; exact he⟩

private theorem unique_partner (hm : m ∈ matchings G s) (hxy : G.Adj x y)
    (hy : ({x, y} : Finset V) ∈ m) {z : V} (hz : ({x, z} : Finset V) ∈ m) :
    z = y := by
  have he : ({x, y} : Finset V) = {x, z} := by
    by_contra hne
    exact disjoint_left.mp ((mem_matchings.mp hm).disj hy hz hne)
      (mem_insert_self _ _) (mem_insert_self _ _)
  have hyz : y ∈ ({x, z} : Finset V) := he ▸ (show y ∈ ({x, y} : Finset V) by simp)
  exact (mem_singleton.mp ((mem_insert.mp hyz).resolve_left hxy.ne')).symm

end

theorem Z_zero (s : Finset V) : Z G s 0 = 1 := by
  rw [Z, sum_eq_single_of_mem ∅ empty_mem_matchings]
  · simp
  · intro m _ hm
    exact zero_pow (fun h => hm (card_eq_zero.mp h))

theorem Z_pos (s : Finset V) {t : ℝ} (ht : 0 ≤ t) : 0 < Z G s t := by
  unfold Z
  refine lt_of_lt_of_le ?_ (single_le_sum
    (fun (m : Finset (Finset V)) _ => pow_nonneg ht m.card) (empty_mem_matchings (G := G) (s := s)))
  simp

theorem Z_erase (s : Finset V) (x : V) (t : ℝ) :
    Z G (s.erase x) t =
      ∑ m ∈ matchings G s, if x ∉ m.biUnion id then t ^ m.card else 0 := by
  have h : matchings G (s.erase x) = (matchings G s).filter (fun m => x ∉ m.biUnion id) := by
    ext m
    rw [mem_matchings_erase, mem_filter]
  rw [Z, h, sum_filter]

theorem vacancy_bounds (s : Finset V) (x : V) (_hx : x ∈ s) {t : ℝ} (ht : 0 ≤ t) :
    0 < vacancy G s x t ∧ vacancy G s x t ≤ 1 := by
  unfold vacancy
  refine ⟨div_pos (Z_pos G _ ht) (Z_pos G _ ht), (div_le_one (Z_pos G s ht)).mpr ?_⟩
  rw [Z_erase, Z]
  refine sum_le_sum (fun m _ => ?_)
  split
  · exact le_rfl
  · exact pow_nonneg ht _

section
variable [G.LocallyFinite]

/-- Resolve a vertex into a monomer or a dimer with one of its neighbors. -/
theorem Z_rec (s : Finset V) (x : V) (hx : x ∈ s) (t : ℝ) :
    Z G s t = Z G (s.erase x) t +
      t * ∑ y ∈ (G.neighborFinset x).filter (fun y => y ∈ s), Z G ((s.erase x).erase y) t := by
  let N := (G.neighborFinset x).filter (fun y => y ∈ s)
  have he : (∑ y ∈ N, t * Z G ((s.erase x).erase y) t) =
      ∑ y ∈ N, ∑ m ∈ matchings G s, if ({x, y} : Finset V) ∈ m then t ^ m.card else 0 := by
    refine sum_congr rfl (fun y hy => ?_)
    obtain ⟨ha, hs⟩ := mem_filter.mp hy
    exact edge_weight hx hs ((G.mem_neighborFinset x y).mp ha) t
  rw [mul_sum, he, sum_comm, Z_erase, ← sum_add_distrib, Z]
  refine sum_congr rfl (fun m hm => ?_)
  by_cases h : x ∈ m.biUnion id
  · obtain ⟨y, hy, hxy, hym⟩ := get_partner hm h
    have hyN : y ∈ N := mem_filter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, hy⟩
    rw [if_neg (not_not.mpr h), zero_add, sum_eq_single_of_mem y hyN, if_pos hym]
    intro z _ hzy
    exact if_neg (fun hz => hzy (unique_partner hm hxy hym hz))
  · rw [if_pos h, sum_eq_zero, add_zero]
    intro y _
    exact if_neg (fun hy => h (mem_biUnion.mpr ⟨{x, y}, hy, mem_insert_self _ _⟩))

theorem vacancy_rec (s : Finset V) (x : V) (hx : x ∈ s) {t : ℝ} (ht : 0 ≤ t) :
    vacancy G s x t = (1 + t * ∑ y ∈ (G.neighborFinset x).filter (fun y => y ∈ s),
      vacancy G (s.erase x) y t)⁻¹ := by
  have h := (Z_pos G (s.erase x) ht).ne'
  unfold vacancy
  rw [← Finset.sum_div, ← mul_div_assoc, ← div_self h, ← add_div,
    inv_div, ← Z_rec G s x hx]

end

/-- Differentiate the finite sum, including the constant empty-matching term. -/
theorem Z_deriv (s : Finset V) (t : ℝ) :
    HasDerivAt (Z G s)
      (∑ m ∈ matchings G s, (m.card : ℝ) * t ^ (m.card - 1)) t := by
  exact HasDerivAt.fun_sum
    (A := fun (m : Finset (Finset V)) (u : ℝ) => u ^ m.card)
    (A' := fun m : Finset (Finset V) => (m.card : ℝ) * t ^ (m.card - 1))
    (u := matchings G s) (fun m _ => hasDerivAt_pow m.card t)

theorem Z_continuous (s : Finset V) : Continuous (Z G s) :=
  continuous_iff_continuousAt.mpr fun t => (Z_deriv G s t).continuousAt

/-- Every edge of a matching covers exactly two vertices. -/
theorem covered_card {s : Finset V} {m : Finset (Finset V)} (hm : m ∈ matchings G s) :
    (m.biUnion id).card = 2 * m.card := by
  have h := mem_matchings.mp hm
  rw [card_biUnion h.disj]
  calc
    _ = ∑ _e ∈ m, (2 : ℕ) := by
      refine sum_congr rfl fun e he => ?_
      obtain ⟨x, y, hxy, rfl⟩ := h.edge e he
      exact card_pair hxy.ne
    _ = _ := by simp [mul_comm]

/-- Sum over all possible locations of a marked monomer, then count the same
objects by first fixing the matching. -/
theorem sum_Z_erase (s : Finset V) (t : ℝ) :
    (∑ x ∈ s, Z G (s.erase x) t) =
      (s.card : ℝ) * Z G s t - 2 * t * deriv (Z G s) t := by
  have hpow (n : ℕ) : t * ((n : ℝ) * t ^ (n - 1)) = (n : ℝ) * t ^ n := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one, pow_succ]; ring
  rw [(Z_deriv G s t).deriv]
  simp_rw [Z_erase]
  rw [sum_comm, Z, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl (fun m hm => ?_)
  have hsub : m.biUnion id ⊆ s := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
    exact (mem_matchings.mp hm).sub e he hxe
  have hf : s.filter (fun x => x ∉ m.biUnion id) = s \ m.biUnion id := by
    ext x
    rw [mem_filter, mem_sdiff]
  have hcard : ((s \ m.biUnion id).card : ℝ) = (s.card : ℝ) - 2 * (m.card : ℝ) := by
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), covered_card G hm,
      Nat.cast_mul, Nat.cast_ofNat]
  rw [← sum_filter, hf, sum_const, nsmul_eq_mul, hcard, mul_assoc (2 : ℝ) t, hpow]
  ring

/-- The derivative of the pressure per vertex at positive activity in a
nonempty finite volume, expressed in terms of the mean vacancy probability. -/
theorem pressure_deriv (s : Finset V) (hs : s.Nonempty) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => Real.log (Z G s u) / (s.card : ℝ))
      ((1 - (∑ x ∈ s, vacancy G s x t) / (s.card : ℝ)) / (2 * t)) t := by
  have hZ := (Z_pos G s ht.le).ne'
  have hn : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  have h := ((Z_deriv G s t).log hZ).div_const (s.card : ℝ)
  rw [← (Z_deriv G s t).deriv] at h
  convert h using 1
  unfold vacancy
  rw [← Finset.sum_div, sum_Z_erase]
  field_simp <;> ring

end Virial.Dimer
