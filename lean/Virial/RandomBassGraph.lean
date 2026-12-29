import Virial.RandomBassBipartite
import Virial.RandomBassDarts
import Virial.RandomBassProfile

/-! Spectral profile of a concrete finite connected regular bipartite graph. -/
noncomputable section
open Matrix Finset SimpleGraph Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Bass

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def modes (hr : G.IsRegularOfDegree d) : Modes V ((d:ℝ)-1) where
  eig := (hermitian G).eigenvalues
  inside := univ.filter fun i => |(hermitian G).eigenvalues i| ≠ (d:ℝ)
  extra := Fintype.card G.Dart - 2 * Fintype.card V + 2
  strict := by
    intro i hi
    rw [sub_add_cancel]
    exact lt_of_le_of_ne (ev_bound (hermitian G) hr i) (mem_filter.mp hi).2

theorem trace_all (hr : G.IsRegularOfDegree d) (hd : 3 ≤ d)
    (hc : G.Connected) (hs : Signs G) (m : ℕ) :
    (((nonbacktracking G)^(2*m)).trace:ℂ) =
      2 * ((((d:ℝ)-1:ℝ):ℂ)^2)^m + (modes G hr).moment m := by
  have he := count_extreme (hermitian G) hr hc hs (by omega)
  let L := (hermitian G).eigenvalues
  let q := (d:ℝ)-1
  let f := fun i => (powerSum q (L i) (2*m) : ℂ)
  let b := fun i => |L i| = (d:ℝ)
  have hh : (∑ i ∈ univ.filter b, f i) = 2 * (((q:ℂ)^2)^m + 1) := by
    have ht (i) (hi : i ∈ univ.filter b) : f i = ((q:ℂ)^2)^m+1 := by
      apply top_even
      rw [show q+1 = (d:ℝ) by unfold q; ring]
      exact (mem_filter.mp hi).2
    have hn : (univ.filter b).card = 2 := he
    rw [sum_congr rfl ht,sum_const,nsmul_eq_mul,hn,Nat.cast_ofNat]
  have hcard : 2 * Fintype.card V ≤ Fintype.card G.Dart := by
    rw [dart_card G hr, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  have hx : ((modes G hr).extra:ℂ) =
      (Fintype.card G.Dart:ℂ) - 2 * (Fintype.card V:ℂ) + 2 := by
    simp only [modes,Nat.cast_add,Nat.cast_sub hcard,Nat.cast_mul,Nat.cast_ofNat]
  rw [trace_formula G hr, Modes.moment_eq,hx]
  conv_lhs => simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_sum]
  have hadd := sum_filter_add_sum_filter_not univ b f
  rw [hh] at hadd
  change (Fintype.card G.Dart:ℂ) - 2 * (Fintype.card V:ℂ) + (∑ i, f i) =
    2 * ((q:ℂ)^2)^m + (_ + ∑ i ∈ univ.filter (fun i => ¬ b i), f i)
  linear_combination -hadd


def traces (hr : G.IsRegularOfDegree d) (hd : 3 ≤ d) (hc : G.Connected) (hs : Signs G) :
    Traces (modes G hr) where
  walks m := ((nonbacktracking G)^(2*m)).trace
  nonneg m := trace_nonneg G _
  formula m := trace_all G hr hd hc hs m

theorem q_pos (hd : 3 ≤ d) : 1 < (d:ℝ)-1 := by
  have : (3:ℝ) ≤ d := by exact_mod_cast hd
  linarith

def graphProfile (hr : G.IsRegularOfDegree d) (hd : 3 ≤ d) (hc : G.Connected) (hs : Signs G)
    {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) : Profile ((d:ℝ)-1) a :=
  (traces G hr hd hc hs).profile (q_pos hd) ha hu

theorem graph_rates (hr : G.IsRegularOfDegree d) (hd : 3 ≤ d) (hc : G.Connected) (hs : Signs G)
    {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) (n : ℕ) :
    (graphProfile G hr hd hc hs ha hu).means.rate n = if n = 0 then 0 else
      (1 - (a^2)^(n+1))*Spectrum.baseline ((d:ℝ)-1) n +
      (a^2)^(n+1) * (((nonbacktracking G)^(2*(n+1))).trace / (4*((n:ℝ)+1))) :=
  rfl

theorem count_inside (hr : G.IsRegularOfDegree d) (hs : Signs G) {x : ℝ}
    (ht : |x| ≠ (d:ℝ)) :
    (modes G hr).label (x^2) =
      if x = 0 then count (hermitian G).eigenvalues x else 2 * count (hermitian G).eigenvalues x := by
  let f := (hermitian G).eigenvalues
  have he : (modes G hr).label (x^2) = ∑ i, if f i ^ 2 = x^2 then 1 else 0 := by
    unfold Modes.label
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have hh : |f i| = (d:ℝ) := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hi,h⟩)
    apply if_neg
    intro he'
    change f i ^ 2 = x ^ 2 at he'
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he' with h|h
    · exact ht (h ▸ hh)
    · rw [h, abs_neg] at hh
      exact ht hh
  rw [he]
  by_cases hx : x = 0
  · subst x
    simp [count,f]
  rw [if_neg hx,two_mul,← count_neg (hermitian G) hs x]
  have hc : count (hermitian G).eigenvalues (-x) = count (hermitian G).eigenvalues x :=
    count_neg _ hs x
  conv_rhs => lhs; rw [hc]
  rw [count,count,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  change (if f i ^ 2 = x^2 then 1 else 0 : ℕ) =
    (if f i = x then 1 else 0) + (if f i = -x then 1 else 0)
  by_cases ha : f i = x
  · have hn : x ≠ -x := by intro h; apply hx; linarith
    simp [ha,hn]
  by_cases hb : f i = -x
  · rw [if_neg ha,if_pos hb,hb,neg_sq,if_pos rfl]
  · have hneq : f i ^ 2 ≠ x^2 := fun h => (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim ha hb
    rw [if_neg ha,if_neg hb,if_neg hneq,add_zero]

theorem count_outside (hr : G.IsRegularOfDegree d) (hs : Signs G) (hc : G.Connected)
    {x : ℝ} (ht : |x| = (d:ℝ)) : count (hermitian G).eigenvalues x = 1 := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at ht
    rw [ht,count_top _ hr hc]
  · rw [abs_of_nonpos hx] at ht
    rw [show x = -(d:ℝ) by linarith,count_neg _ hs,count_top _ hr hc]

structure Base (d : ℕ) where
  order : ℕ
  graph : SimpleGraph (Fin order)
  regular : graph.IsRegularOfDegree d
  connected : graph.Connected
  bipartite : Signs graph

namespace Base

def profile (F : Base d) (hd : 3 ≤ d) {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) :=
  graphProfile F.graph F.regular hd F.connected F.bipartite ha hu

def characteristic (F : Base d) := (F.graph.adjMatrix ℝ).charpoly

theorem multiplicities {F H : Base d} (hd : 3 ≤ d) {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1)
    (he : (F.profile hd ha hu).adj = (H.profile hd ha hu).adj) (x : ℝ) :
    F.characteristic.roots.count x = H.characteristic.roots.count x := by
  rw [characteristic,characteristic,root_count (hermitian F.graph),root_count (hermitian H.graph)]
  by_cases ht : |x| = (d:ℝ)
  · rw [count_outside _ F.regular F.bipartite F.connected ht,
      count_outside _ H.regular H.bipartite H.connected ht]
  have hx : (modes F.graph F.regular).label (x^2) = (modes H.graph H.regular).label (x^2) :=
    congrFun he (x^2)
  rw [count_inside _ F.regular F.bipartite ht,count_inside _ H.regular H.bipartite ht] at hx
  split at hx <;> omega


theorem reconstruct (F : Base d) :
    (F.characteristic.roots.map (fun t => Polynomial.X - Polynomial.C t)).prod =
    F.characteristic := by
  unfold characteristic
  rw [(hermitian F.graph).roots_charpoly_eq_eigenvalues, Multiset.map_map,
    (hermitian F.graph).charpoly_eq]
  rfl

theorem characteristic_eq {F H : Base d} (hd : 3 ≤ d) {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1)
    (he : (F.profile hd ha hu).adj = (H.profile hd ha hu).adj) :
    F.characteristic = H.characteristic := by
  have heq := Multiset.ext.mpr (multiplicities hd ha hu he)
  exact F.reconstruct.symm.trans ((congrArg (fun s : Multiset ℝ =>
    (s.map fun t => Polynomial.X - Polynomial.C t).prod) heq).trans H.reconstruct)

end Base
end Virial.RandomMatching.Inverse.Bass
