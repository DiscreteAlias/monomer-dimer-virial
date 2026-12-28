import Virial.RandomOccup

/-!
# Products of eligible counts

For a fixed union each position of a tuple is encoded by a subset of the
union. This leaves at most two choices per edge and position.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Occupancy

variable {n r e : ℕ}

private theorem sub_row {s t : Finset (Fin n × Fin r)} (h : s ⊆ t) (i : Fin n) :
    (s.filter (fun a => a.1 = i)).card ≤ (t.filter (fun a => a.1 = i)).card := by
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨h (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩

theorem eligible_union {s t : Finset (Fin n × Fin r)} (hs : Eligible s) (ht : Eligible t) :
    Eligible (s ∪ t) := by
  intro i hi
  have hs' := sub_row (show s ⊆ s ∪ t from subset_union_left) i
  have ht' := sub_row (show t ⊆ s ∪ t from subset_union_right) i
  have hs₀ : s.filter (fun a => a.1 = i) = ∅ :=
    card_eq_zero.mp (by have := hs i; omega)
  have ht₀ : t.filter (fun a => a.1 = i) = ∅ :=
    card_eq_zero.mp (by have := ht i; omega)
  rw [filter_union,hs₀,ht₀] at hi
  simp at hi

theorem double_of_subset {s t : Finset (Fin n × Fin r)} (h : s ⊆ t)
    (hs : Eligible s) (ht : DoubleRows t) : DoubleRows s := by
  intro i
  have h₁ := sub_row h i
  have h₂ := hs i
  rcases ht i with h₃|h₃ <;> omega

def eligibleThrough (p : Pairing n r) (m : ℕ) : Finset (Finset (Fin n × Fin r)) :=
  univ.filter (fun s => s.card ≤ m ∧ Eligible s ∧ Eligible (s.image p))

theorem mem_eligibleThrough {p : Pairing n r} {m : ℕ} {s : Finset (Fin n × Fin r)} :
    s ∈ eligibleThrough p m ↔ s.card ≤ m ∧ Eligible s ∧ Eligible (s.image p) := by
  simp [eligibleThrough]

theorem card_eligibleThrough (p : Pairing n r) (m : ℕ) :
    (eligibleThrough p m).card = ∑ e ∈ range (m+1), (eligiblePairs p e).card := by
  let F := (univ : Finset (Finset (Fin n × Fin r))).filter
    (fun s => Eligible s ∧ Eligible (s.image p))
  have he : eligibleThrough p m = F.filter (fun s => s.card ∈ range (m+1)) := by
    ext s
    simp only [mem_eligibleThrough,F,mem_filter,mem_univ,mem_range_succ_iff]
    tauto
  rw [he, ← sum_card_fiberwise_eq_card_filter]
  refine sum_congr rfl fun e _ => congrArg Finset.card ?_
  ext s
  simp only [F,mem_filter,mem_univ,mem_eligiblePairs]
  tauto

private theorem tuple_bound {α : Type*} [DecidableEq α] (F H : Finset (Finset α))
    {m k : ℕ} (U : (Fin k → ↥F) → Finset α)
    (hu : ∀ f, U f ∈ H) (hs : ∀ f i, (f i).val ⊆ U f)
    (hH : ∀ s ∈ H, s.card ≤ m) :
    F.card^k ≤ 2^(m*k) * H.card := by
  let X := (univ : Finset (Fin k → ↥F))
  have hx : X.card = F.card^k := by
    rw [card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]
  have he : X.filter (fun f => U f ∈ H) = X := filter_eq_self.mpr fun f _ => hu f
  calc
    _ = (X.filter (fun f => U f ∈ H)).card := by rw [he,hx]
    _ = ∑ s ∈ H, (X.filter (fun f => U f = s)).card := by
      rw [← sum_card_fiberwise_eq_card_filter]
    _ ≤ ∑ _s ∈ H, 2^(m*k) := by
      refine sum_le_sum fun s h => ?_
      let V := X.filter (fun f => U f = s)
      let g : ↥V → (Fin k → ↥s.powerset) :=
        fun f i => ⟨(f.val i).val,mem_powerset.mpr (by
          rw [← (mem_filter.mp f.property).2]
          exact hs f.val i)⟩
      have hi : Function.Injective g := by
        intro f₁ f₂ hg
        apply Subtype.ext
        funext i
        exact Subtype.ext (congrArg (fun x : ↥s.powerset => x.val) (congrFun hg i))
      have hv := Fintype.card_le_of_injective g hi
      rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
        card_powerset,← pow_mul] at hv
      exact hv.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right k (hH s h)))
    _ = _ := by simp [Nat.mul_comm]

theorem eligible_pow (p : Pairing n r) (e k : ℕ) :
    (eligiblePairs p e).card^k ≤
      2^(k*e*k) * ∑ j ∈ range (k*e+1), (eligiblePairs p j).card := by
  let F := eligiblePairs p e
  let U (f : Fin k → ↥F) (t : Finset (Fin k)) := t.biUnion (fun i => (f i).val)
  have ok (f : Fin k → ↥F) (t : Finset (Fin k)) :
      U f t ∈ eligibleThrough p (t.card*e) := by
    induction t using Finset.induction_on with
    | empty => simp [U,mem_eligibleThrough,Eligible]
    | @insert i t hi ih =>
      obtain ⟨h₁,h₂,h₃⟩ := mem_eligibleThrough.mp ih
      obtain ⟨he,hs,ht⟩ := mem_eligiblePairs.mp (f i).property
      have hu : U f (insert i t) = (f i).val ∪ U f t := by
        ext x
        simp only [U,mem_biUnion,mem_insert,mem_union]
        constructor
        · rintro ⟨j,hj,hx⟩
          rcases hj with rfl|hj
          · exact Or.inl hx
          · exact Or.inr ⟨j,hj,hx⟩
        · rintro (hx|⟨j,hj,hx⟩)
          · exact ⟨i,Or.inl rfl,hx⟩
          · exact ⟨j,Or.inr hj,hx⟩
      rw [hu,card_insert_of_notMem hi,mem_eligibleThrough,image_union]
      refine ⟨?_,eligible_union hs h₂,eligible_union ht h₃⟩
      refine (card_union_le _ _).trans ?_
      rw [he,Nat.succ_mul]
      omega
  rw [← card_eligibleThrough]
  apply tuple_bound F _ (fun f => U f univ)
  · intro f
    simpa only [card_univ,Fintype.card_fin] using ok f univ
  · intro f i a ha
    exact mem_biUnion.mpr ⟨i,mem_univ _,ha⟩
  · exact fun _ h => (mem_eligibleThrough.mp h).1

end Virial.RandomMatching.Occupancy
