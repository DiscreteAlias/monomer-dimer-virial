import Virial.RandomBicycleWeight

/-!
# Splitting the second moment on the actual stub pairing
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle

variable {n d : ℕ} {p : Pairing n d} {s u : EdgeSet n d}

abbrev Pair (n d : ℕ) := EdgeSet n d × EdgeSet n d

def apart (p : Pairing n d) (z : Pair n d) :=
  z.1 ≠ z.2 ∧ (vertices p z.1 ∩ vertices p z.2).card = 0

def critical (p : Pairing n d) (z : Pair n d) :=
  z.1 ≠ z.2 ∧ (vertices p z.1 ∩ vertices p z.2).Nonempty ∧
    (z.1 ∪ z.2).card = (vertices p (z.1 ∪ z.2)).card + 2

def high (p : Pairing n d) (z : Pair n d) :=
  (vertices p (z.1 ∪ z.2)).card + 3 ≤ (z.1 ∪ z.2).card

theorem critical_attachments (hs : Support p s) (hu : Support p u) (hc : critical p (s,u)) :
    let W := vertices p s ∩ vertices p u
    vertices p (s ∩ u) = W ∧
    ((attaches p s (s ∩ u) W = 2 ∧ branching p s W = 0) ∨
     (attaches p s (s ∩ u) W = 1 ∧ branching p s W = 1)) := by
  obtain ⟨hne,hm,he⟩ := hc
  change (s ∪ u).card = (vertices p (s ∪ u)).card + 2 at he
  have h := union_size hs hu
  have heq : (s ∩ u).card = (vertices p s ∩ vertices p u).card := by omega
  exact ⟨common_exact hs hu hne heq,two_cases hs hu hne hm heq⟩

def selected (t : ℕ) (p : Pairing n d) (P : Pair n d → Prop) :=
  ((family p t) ×ˢ (family p t)).filter P

def cross (t : ℕ) (p : Pairing n d) (P : Pair n d → Prop) :=
  ∑ z ∈ selected t p P, weight t p z.1 * weight t p z.2

def diagonal (t : ℕ) (p : Pairing n d) := ∑ s ∈ family p t, (weight t p s)^2
private theorem cross_eq (t : ℕ) (p : Pairing n d) (P : Pair n d → Prop) :
    cross t p P = ∑ s ∈ family p t, ∑ u ∈ family p t,
      if P (s,u) then weight t p s * weight t p u else 0 := by
  rw [cross,selected,sum_filter,sum_product]

theorem square (p : Pairing n d) (t : ℕ) :
    statistic t p ^ 2 = diagonal t p + cross t p (apart p) +
      cross t p (critical p) + cross t p (high p) := by
  have hd : diagonal t p = ∑ s ∈ family p t, ∑ u ∈ family p t,
      if s = u then weight t p s * weight t p u else 0 := by
    refine sum_congr rfl fun s hs => ?_
    simp [hs,sq]
  rw [sq,statistic,sum_mul,hd,cross_eq,cross_eq,cross_eq,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  have a := (mem_family.mp hs).1
  have b := (mem_family.mp hu).1
  by_cases he : s = u
  · subst u
    have h := a.size
    have hh : ¬ (vertices p s).card + 3 ≤ s.card := by omega
    simp [apart,critical,high,hh]
  have hle := common_le a b he
  have heq := union_size a b
  simp only [apart,critical,high,he,ne_eq,not_false_eq_true,true_and,
    if_false,← card_pos]
  split_ifs <;> first | omega | ring

theorem diagonal_bound (p : Pairing n d) (t : ℕ) :
    diagonal t p ≤ (family p t).card * polyWeight t ^ 2 := by
  unfold diagonal
  calc
    _ ≤ ∑ _s ∈ family p t, polyWeight t ^ 2 := by
      refine sum_le_sum fun s hs => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (weight_bound hs) _
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem absolute_cross (p : Pairing n d) (t : ℕ) (P : Pair n d → Prop) :
    |cross t p P| ≤ (selected t p P).card * polyWeight t ^ 2 := by
  unfold cross
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _z ∈ selected t p P, polyWeight t ^ 2 := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hz).1
      rw [abs_mul,sq]
      exact mul_le_mul (weight_bound ha) (weight_bound hb) (abs_nonneg _)
        ((abs_nonneg _).trans (weight_bound ha))
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end Virial.RandomMatching.Bicycle
