import Virial.RandomOccup

/-!
# Occupied rows and the exact count with two stubs per occupied row
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching

variable {n r e : ℕ}

def occupiedRows (s : Finset (Fin n × Fin r)) : Finset (Fin n) :=
  s.image Prod.fst

theorem mem_occupiedRows {s : Finset (Fin n × Fin r)} {i : Fin n} :
    i ∈ occupiedRows s ↔ (s.filter (fun a => a.1 = i)).card ≠ 0 := by
  rw [occupiedRows, mem_image, ← Nat.pos_iff_ne_zero, card_pos]
  constructor
  · rintro ⟨a,ha,he⟩
    exact ⟨a,mem_filter.mpr ⟨ha,he⟩⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩

theorem sum_occupiedRows (s : Finset (Fin n × Fin r)) :
    ∑ i ∈ occupiedRows s, (s.filter (fun a => a.1 = i)).card = s.card := by
  have he : s.filter (fun a => Prod.fst a ∈ occupiedRows s) = s := by
    refine filter_eq_self.mpr fun a ha => ?_
    exact mem_image.mpr ⟨a,ha,rfl⟩
  conv => rhs; rw [← he]
  rw [← sum_card_fiberwise_eq_card_filter]

theorem DoubleRows.card_eq {s : Finset (Fin n × Fin r)} (hs : DoubleRows s) :
    s.card = 2 * (occupiedRows s).card := by
  rw [← sum_occupiedRows s]
  calc
    _ = ∑ _i ∈ occupiedRows s, 2 := by
      refine sum_congr rfl fun i hi => ?_
      exact (hs i).resolve_left (mem_occupiedRows.mp hi)
    _ = _ := by simp [Nat.mul_comm]

theorem Eligible.card_lt {s : Finset (Fin n × Fin r)} (hs : Eligible s)
    (hd : ¬ DoubleRows s) : 2 * (occupiedRows s).card < s.card := by
  unfold DoubleRows at hd
  push_neg at hd
  obtain ⟨j,hj,hj'⟩ := hd
  calc
    _ = ∑ _i ∈ occupiedRows s, 2 := by simp [Nat.mul_comm]
    _ < ∑ i ∈ occupiedRows s, (s.filter (fun a => a.1 = i)).card := by
      apply sum_lt_sum
      · intro i hi
        have := mem_occupiedRows.mp hi
        have h := hs i
        omega
      · have h := hs j
        exact ⟨j,mem_occupiedRows.mpr hj,by omega⟩
    _ = s.card := sum_occupiedRows s

namespace Occupancy

def labels (s : Finset (Fin n × Fin r)) (i : Fin n) : Finset (Fin r) :=
  univ.filter (fun j => (i,j) ∈ s)

theorem mem_labels {s : Finset (Fin n × Fin r)} {i : Fin n} {j : Fin r} :
    j ∈ labels s i ↔ (i,j) ∈ s := by
  simp [labels]

theorem card_labels (s : Finset (Fin n × Fin r)) (i : Fin n) :
    (labels s i).card = (s.filter (fun a => a.1 = i)).card := by
  apply card_bij (fun j _ => (i,j))
  · intro j hj
    exact mem_filter.mpr ⟨mem_labels.mp hj,rfl⟩
  · intro j _ k _ he
    exact congrArg Prod.snd he
  · rintro ⟨x,j⟩ hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    change x = i at he
    subst x
    exact ⟨j,mem_labels.mpr hj,rfl⟩

abbrev LabelPair (r : ℕ) := ↥((univ : Finset (Fin r)).powersetCard 2)

def ofLabels (t : Finset (Fin n)) (f : ↥t → LabelPair r) :
    Finset (Fin n × Fin r) :=
  univ.filter (fun a => ∃ hi : a.1 ∈ t, a.2 ∈ (f ⟨a.1,hi⟩).val)

theorem labels_ofLabels {t : Finset (Fin n)} (f : ↥t → LabelPair r)
    {i : Fin n} (hi : i ∈ t) :
    labels (ofLabels t f) i = (f ⟨i,hi⟩).val := by
  ext j
  rw [mem_labels, ofLabels, mem_filter]
  exact ⟨fun h => by obtain ⟨_,hj⟩ := h.2; exact hj,
    fun h => ⟨mem_univ _,hi,h⟩⟩

theorem card_ofLabels (t : Finset (Fin n)) (f : ↥t → LabelPair r) (i : Fin n) :
    ((ofLabels t f).filter (fun a => a.1 = i)).card = if i ∈ t then 2 else 0 := by
  rw [← card_labels]
  by_cases hi : i ∈ t
  · rw [labels_ofLabels f hi, if_pos hi]
    exact (mem_powersetCard.mp (f ⟨i,hi⟩).property).2
  · have he : labels (ofLabels t f) i = ∅ := by
      ext j
      simp [mem_labels, ofLabels, hi]
    rw [he,card_empty,if_neg hi]

theorem card_double_fiber (r : ℕ) (t : Finset (Fin n)) :
    ((univ : Finset (Finset (Fin n × Fin r))).filter
      (fun s => DoubleRows s ∧ occupiedRows s = t)).card =
      (r.choose 2)^t.card := by
  have hc : (univ : Finset (↥t → LabelPair r)).card = (r.choose 2)^t.card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_coe]
    simp [LabelPair, card_powersetCard]
  rw [← hc]
  symm
  apply card_bij (fun f _ => ofLabels t f)
  · intro f _
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro i
      rw [card_ofLabels]
      split <;> simp
    · ext i
      rw [mem_occupiedRows, card_ofLabels]
      by_cases hi : i ∈ t <;> simp [hi]
  · intro f _ g _ he
    funext i
    apply Subtype.ext
    change ofLabels t f = ofLabels t g at he
    rw [← labels_ofLabels f i.property, ← labels_ofLabels g i.property, he]
  · intro s hs
    obtain ⟨hd,he⟩ := (mem_filter.mp hs).2
    have hc' (i : ↥t) : (labels s i.val).card = 2 := by
      rw [card_labels]
      exact (hd _).resolve_left (mem_occupiedRows.mp (by rw [he]; exact i.property))
    let f : ↥t → LabelPair r := fun i =>
      ⟨labels s i.val, mem_powersetCard.mpr ⟨subset_univ _,hc' i⟩⟩
    refine ⟨f,mem_univ _,?_⟩
    change ofLabels t f = s
    ext a
    rw [ofLabels,mem_filter]
    constructor
    · rintro ⟨_,hi,hj⟩
      exact mem_labels.mp (show a.2 ∈ labels s a.1 from hj)
    · intro ha
      have hi : a.1 ∈ t := by
        rw [← he]
        exact mem_image.mpr ⟨a,ha,rfl⟩
      exact ⟨mem_univ _,hi,mem_labels.mpr ha⟩

end Occupancy

theorem card_doubleSets (n r a : ℕ) :
    (doubleSets n r (2*a)).card = n.choose a * (r.choose 2)^a := by
  let F := (univ : Finset (Finset (Fin n × Fin r))).filter DoubleRows
  let T := (univ : Finset (Fin n)).powersetCard a
  have he : doubleSets n r (2*a) = F.filter (fun s => occupiedRows s ∈ T) := by
    ext s
    rw [mem_doubleSets, mem_filter]
    have hF : s ∈ F ↔ DoubleRows s := by simp [F]
    have hT : occupiedRows s ∈ T ↔ (occupiedRows s).card = a := by simp [T]
    rw [hF,hT]
    constructor
    · rintro ⟨hc,hd⟩
      exact ⟨hd,by have := hd.card_eq; omega⟩
    · rintro ⟨hd,hc⟩
      exact ⟨by rw [hd.card_eq,hc],hd⟩
  rw [he, ← sum_card_fiberwise_eq_card_filter]
  calc
    _ = ∑ _t ∈ T, (r.choose 2)^a := by
      refine sum_congr rfl fun t ht => ?_
      have ht' : t.card = a := (mem_powersetCard.mp ht).2
      rw [show F.filter (fun s => occupiedRows s = t) =
          univ.filter (fun s => DoubleRows s ∧ occupiedRows s = t) by
        ext s; simp [F]]
      rw [Occupancy.card_double_fiber,ht']
    _ = _ := by simp [T,card_powersetCard]

theorem card_doubleSets_odd (n r a : ℕ) :
    (doubleSets n r (2*a+1)).card = 0 := by
  rw [card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨hc,hd⟩ := mem_doubleSets.mp hs
  have := hd.card_eq
  omega

end Virial.RandomMatching
