import Virial.RandomConnectedJump

/-!
# Reading the two local moments on the original class law

The following finite sums use only single and double extensions of a
fixed list of pairs. They involve no coupled samples. The diagonal and
incompatible terms are included with their actual probabilities.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

variable {n r m : ℕ} {P : Law (Pairing n r)} {A : ℝ}


/-- A physical cycle using a frozen source. Index j has length 2*(j+1). -/
def nearby (U : EdgeSet n r) (j : Fin m) : Finset (Prescription n r) :=
  (words n r j).filter fun a => ∃ d ∈ a, d.1 ∈ U

theorem nearby_realized (U : EdgeSet n r) (j : Fin m) (p : Pairing n r) :
    (nearby U j).filter (fun a => Fits a p) =
      ((circuits p (lengthOf j)).filter fun t => ¬ Disjoint U t).image (word p) := by
  have ht (t : EdgeSet n r) : (∃ d ∈ word p t, d.1 ∈ U) ↔ ¬ Disjoint U t := by
    rw [not_disjoint_iff]
    constructor
    · rintro ⟨d,hd,hu⟩
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
      exact ⟨x,hu,mem_toList.mp hx⟩
    · rintro ⟨x,hu,hx⟩
      exact ⟨(x,p x),List.mem_map.mpr ⟨x,mem_toList.mpr hx,rfl⟩,hu⟩
  have hh : (words n r j).filter (fun a => Fits a p) =
      (circuits p (lengthOf j)).image (word p) := realized_patterns p (index j)
  ext a
  rw [nearby,mem_filter,mem_filter]
  constructor
  · rintro ⟨⟨hw,hm⟩,hf⟩
    have ha : a ∈ (words n r j).filter (fun a => Fits a p) := mem_filter.mpr ⟨hw,hf⟩
    rw [hh] at ha
    obtain ⟨t,hc,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨hc,(ht t).mp hm⟩,rfl⟩
  · intro ha
    obtain ⟨t,hc,rfl⟩ := mem_image.mp ha
    have hm : word p t ∈ (words n r j).filter (fun a => Fits a p) := by
      rw [hh]
      exact mem_image_of_mem _ (mem_filter.mp hc).1
    exact ⟨⟨(mem_filter.mp hm).1,(ht t).mpr (mem_filter.mp hc).2⟩,word_self _ _⟩

def present (a : Prescription n r) (p : Pairing n r) : ℝ := if Fits a p then 1 else 0

theorem touching_sum (U : EdgeSet n r) (j : Fin m) (p : Pairing n r) :
    touching U j p = ∑ a ∈ nearby U j, present a p := by
  unfold present
  rw [← sum_filter, nearby_realized, sum_const,nsmul_eq_mul,mul_one,
    card_image_of_injective _ (word_injective p)]
  rfl

theorem present_join (a b : Prescription n r) (p : Pairing n r) :
    present (a ++ b) p = present a p * present b p := by
  have he : Fits (a ++ b) p ↔ Fits a p ∧ Fits b p := by
    constructor
    · exact fun h => ⟨fun d hd => h d (List.mem_append.mpr (Or.inl hd)),
        fun d hd => h d (List.mem_append.mpr (Or.inr hd))⟩
    · intro h d hd
      exact (List.mem_append.mp hd).elim (h.1 d) (h.2 d)
  unfold present
  rw [if_congr he rfl rfl]
  split_ifs <;> simp_all

def extensions (P : Law (Pairing n r)) (a : Prescription n r)
    (U : EdgeSet n r) (j : Fin m) :=
  ∑ b ∈ nearby U j, prob P (a ++ b)

def doubleExtensions (P : Law (Pairing n r)) (a : Prescription n r)
    (U : EdgeSet n r) (j : Fin m) :=
  ∑ b ∈ nearby U j, ∑ c ∈ nearby U j, prob P (a ++ (b ++ c))

theorem first_reading (P : Law (Pairing n r)) (a : Prescription n r)
    (U : EdgeSet n r) (j : Fin m) :
    extensions P a U j = expectation P (fun p => present a p * touching U j p) := by
  change (∑ b ∈ nearby U j, expectation P (present (a ++ b))) = _
  simp only [expectation, touching_sum, present_join, mul_sum]
  rw [sum_comm]

theorem second_reading (P : Law (Pairing n r)) (a : Prescription n r)
    (U : EdgeSet n r) (j : Fin m) :
    doubleExtensions P a U j = expectation P (fun p => present a p * touching U j p ^ 2) := by
  change (∑ b ∈ nearby U j, ∑ c ∈ nearby U j, expectation P (present (a ++ (b ++ c)))) = _
  rw [show expectation P (fun p => present a p * touching U j p ^ 2) =
      ∑ p, ∑ b ∈ nearby U j, ∑ c ∈ nearby U j, P.mass p *
        (present a p * (present b p * present c p)) by
    simp only [expectation,touching_sum,sq,← mul_sum,← sum_mul]]
  simp only [expectation,present_join]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

/-- Unnormalized to avoid division on impossible transcripts. -/
def centeredBill (P : Law (Pairing n r)) (a : Prescription n r)
    (U : EdgeSet n r) (j : Fin m) (c : ℝ) :=
  doubleExtensions P a U j - 2*c*extensions P a U j + c^2*prob P a

theorem square_reading (hP : Blocks P A) (a : Prescription n r) (U : EdgeSet n r)
    (j : Fin m) (c : ℝ) :
    prob P a * squareCost P a U j c = centeredBill P a U j c := by
  unfold squareCost refreshed centeredBill
  rw [← force_condition hP a (fun q => (touching U j q - c)^2),second_reading,first_reading]
  change _ = _ - _ + c^2 * expectation P (present a)
  simp only [expectation,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : Fits a p <;> simp only [present,hp, if_true, if_false] <;> ring

end Virial.RandomMatching.Connected
