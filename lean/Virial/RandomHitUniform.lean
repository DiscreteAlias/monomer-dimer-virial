import Virial.RandomMark
import Virial.RandomCircuit

/-!
# A union bound for symmetric families of stub sets

A common permutation of rows and a common permutation of local labels
act transitively on single stubs. They preserve both row eligibility
and the total number of stubs in a set.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Hit

variable {n r d : ℕ}

def exchange (x y : Fin n × Fin r) : Pairing n r :=
  Equiv.prodCongr (Equiv.swap x.1 y.1) (Equiv.swap x.2 y.2)

theorem exchange_apply (x y : Fin n × Fin r) : exchange x y x = y := by
  exact Prod.ext (Equiv.swap_apply_left x.1 y.1) (Equiv.swap_apply_left x.2 y.2)

theorem exchange_eligible {s : EdgeSet n r} (hs : Eligible s) (x y : Fin n × Fin r) :
    Eligible (s.image (exchange x y)) := by
  intro i
  let e : Equiv.Perm (Fin n) := Equiv.swap x.1 y.1
  have he (a : Fin n × Fin r) : (exchange x y a).1 = i ↔ a.1 = e.symm i :=
    e.apply_eq_iff_eq_symm_apply
  rw [filter_image, card_image_of_injective _ (exchange x y).injective]
  simp_rw [he]
  exact hs _

theorem exchange_sum {D : Finset (EdgeSet n r)}
    (hs : ∀ t ∈ D, ∀ x y, t.image (exchange x y) ∈ D) (x y : Fin n × Fin r) :
    (∑ t ∈ D, mark (x ∈ t)) = ∑ t ∈ D, mark (y ∈ t) := by
  let e := exchange x y
  have hinj : Function.Injective (fun t : EdgeSet n r => t.image e) := by
    intro t u h
    have he := congrArg (fun v : EdgeSet n r => v.image e.symm) h
    simpa [image_image, Function.comp_def] using he
  have hD : D.image (fun t => t.image e) = D := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injective D hinj).symm.le
    intro u hu
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
    exact hs t ht x y
  calc
    _ = ∑ t ∈ D, mark (y ∈ t.image e) := by
      refine sum_congr rfl fun t _ => ?_
      have he : e x = y := exchange_apply _ _
      have hm : y ∈ t.image e ↔ x ∈ t := by
        constructor
        · intro h
          obtain ⟨z, hz, hzy⟩ := mem_image.mp h
          rw [← e.injective (hzy.trans he.symm)]
          exact hz
        · exact fun h => mem_image.mpr ⟨x, h, he⟩
      rw [hm]
    _ = ∑ t ∈ D.image (fun t => t.image e), mark (y ∈ t) := by rw [sum_image hinj.injOn]
    _ = _ := by rw [hD]

theorem exchange_mean (hn : 0 < n) (hr : 0 < r) {D : Finset (EdgeSet n r)}
    (hd : ∀ t ∈ D, t.card = d) (hs : ∀ t ∈ D, ∀ x y, t.image (exchange x y) ∈ D)
    (x : Fin n × Fin r) :
    (∑ t ∈ D, mark (x ∈ t)) = (d : ℝ) * D.card / ((n : ℝ)*r) := by
  have hp : 0 < (n : ℝ)*r := mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hr)
  rw [eq_div_iff hp.ne']
  calc
    _ = ∑ _y : Fin n × Fin r, ∑ t ∈ D, mark (x ∈ t) := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Nat.cast_mul, mul_comm]
    _ = ∑ y : Fin n × Fin r, ∑ t ∈ D, mark (y ∈ t) :=
      sum_congr rfl fun y _ => exchange_sum hs x y
    _ = ∑ _t ∈ D, (d : ℝ) := by
      rw [sum_comm]
      refine sum_congr rfl fun t ht => ?_
      rw [mark_sum, show univ.filter (fun y => y ∈ t) = t by ext; simp, hd t ht]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem hit_union (s t : EdgeSet n r) :
    mark (¬ Disjoint s t) ≤ ∑ x ∈ s, mark (x ∈ t) := by
  by_cases h : Disjoint s t
  · rw [mark_of_false (not_not.mpr h)]
    exact sum_nonneg fun _ _ => mark_nonneg _
  · obtain ⟨x,hxs,hxt⟩ := Finset.not_disjoint_iff.mp h
    refine le_trans ?_ (single_le_sum (f := fun y => mark (y ∈ t))
      (fun _ _ => mark_nonneg _) hxs)
    exact ((mark_of_true h).trans (mark_of_true hxt).symm).le

theorem uniform (hn : 0 < n) (hr : 0 < r) {D : Finset (EdgeSet n r)}
    (hd : ∀ t ∈ D, t.card = d) (hs : ∀ t ∈ D, ∀ x y, t.image (exchange x y) ∈ D)
    (s : EdgeSet n r) :
    (∑ t ∈ D, mark (¬ Disjoint s t)) ≤ (s.card : ℝ) * d / ((n : ℝ)*r) * D.card := by
  calc
    _ ≤ ∑ t ∈ D, ∑ x ∈ s, mark (x ∈ t) := sum_le_sum fun t _ => hit_union s t
    _ = ∑ _x ∈ s, (d : ℝ) * D.card / ((n : ℝ)*r) := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => exchange_mean hn hr hd hs x
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem eligible (hn : 0 < n) (hr : 0 < r) (s : EdgeSet n r) (d : ℕ) :
    (∑ t ∈ eligibleSets n r d, mark (¬ Disjoint s t)) ≤
      (s.card : ℝ) * d / ((n : ℝ)*r) * (eligibleSets n r d).card := by
  refine uniform hn hr (fun t ht => (mem_eligibleSets.mp ht).1) ?_ s
  intro t ht x y
  obtain ⟨hc,he⟩ := mem_eligibleSets.mp ht
  exact mem_eligibleSets.mpr ⟨(card_image_of_injective _ (exchange x y).injective).trans hc,
    exchange_eligible he x y⟩

end Virial.RandomMatching.Hit
