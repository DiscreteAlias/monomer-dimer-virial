import Virial.RandomLiftModel
import Mathlib.Logic.Equiv.Sum

/-! A connected regular bipartite base of positive degree admits a
two-sided labelling at every admissible sheet count. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Bass Estimation

variable {n N r : ℕ} (F : Base r)

theorem incident_sum (f : Fin F.order → ℕ) :
    (∑ e : F.graph.Dart, f e.fst) = r * ∑ x, f x := by
  have hs (x : Fin F.order) : (∑ e : F.graph.Dart, if e.fst = x then f x else 0) = r*f x := by
    rw [← sum_filter,sum_const,smul_eq_mul,source_count,F.regular.degree_eq]
  rw [mul_sum,← sum_congr rfl (fun x _ => hs x),sum_comm]
  simp

theorem balanced (hr : 0 < r) :
    ∃ P : Fin F.order → Prop,
      Fintype.card {x // P x} = Fintype.card {x // ¬P x} ∧
      ∀ i j, F.graph.Adj i j → (P i ↔ ¬P j) := by
  obtain ⟨s,hs,he⟩ := F.bipartite
  let P := fun i => s i = 1
  have h (i j) (hij : F.graph.Adj i j) : P i ↔ ¬P j := by
    unfold P
    rw [he i j hij]
    constructor
    · intro hx hy; linarith
    · intro hy
      have h' : s j ^ 2 = (1:ℝ)^2 := by rw [sq,hs,one_pow]
      have hn := (sq_eq_sq_iff_eq_or_eq_neg.mp h').resolve_left hy
      linarith
  refine ⟨P,?_,h⟩
  let e : Equiv.Perm F.graph.Dart := ⟨fun d => d.symm,fun d => d.symm,fun _ => rfl,fun _ => rfl⟩
  let f := fun i => if P i then 1 else (0:ℕ)
  let g := fun i => if ¬P i then 1 else (0:ℕ)
  have ht : r * (∑ i, f i) = r * ∑ i, g i := by
    rw [← incident_sum,← incident_sum,← Equiv.sum_comp e (fun d => g d.fst)]
    refine sum_congr rfl fun d _ => ?_
    change (if P d.fst then 1 else (0:ℕ)) = if ¬ P d.snd then 1 else 0
    exact if_congr (h _ _ d.adj) rfl rfl
  have hc := Nat.eq_of_mul_eq_mul_left hr ht
  simpa only [f,g,← sum_filter,sum_const,smul_eq_mul,mul_one,Fintype.card_subtype] using hc

theorem chart_exists (hr : 0 < r) (hn : 2*n = F.order*N) : Nonempty (Chart F n N) := by
  obtain ⟨P,hc,he⟩ := balanced F hr
  let L := {x // P x}
  let R := {x // ¬ P x}
  have ho : Fintype.card L + Fintype.card R = F.order := by
    simpa only [L,R,Fintype.card_sum,Fintype.card_fin] using Fintype.card_congr (Equiv.sumCompl P)
  have hl : n = Fintype.card L * N := by
    have hv : F.order = 2 * Fintype.card L := by
      change Fintype.card L = Fintype.card R at hc
      omega
    rw [hv,mul_assoc] at hn
    omega
  have ht : n = Fintype.card R * N := by
    change Fintype.card L = Fintype.card R at hc
    rw [← hc,hl]
  let l : Fin n ≃ L × Fin N := Fintype.equivOfCardEq (by rw [Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin,hl])
  let t : Fin n ≃ R × Fin N := Fintype.equivOfCardEq (by rw [Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin,ht])
  let e : Row n ≃ Fin F.order × Fin N :=
    (Equiv.sumCongr l t).trans ((Equiv.sumProdDistrib L R (Fin N)).symm.trans
      (Equiv.prodCongr (Equiv.sumCompl P) (Equiv.refl _)))
  refine ⟨e,?_⟩
  have hL (i : Fin n) : P (e (.inl i)).1 := (l i).1.property
  have hR (i : Fin n) : ¬P (e (.inr i)).1 := (t i).1.property
  rintro (i|i) (j|j) h
  · exact ((he _ _ h).mp (hL i) (hL j)).elim
  · trivial
  · trivial
  · exact (hR i ((he _ _ h).mpr (hR j))).elim

end Virial.RandomMatching.Inverse.Lift
