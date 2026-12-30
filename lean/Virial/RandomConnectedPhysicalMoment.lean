import Virial.RandomConnectedDecode

/-!
# The two script sums bound moments of a physical count

The integer count uses the set of distinct physical prescriptions.
The proof includes incompatible unions, which have zero mass, and
does not throw away the diagonal of the square.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

open Residual
variable {n d u v k : ℕ} {x y : Port n} {F : Prescription n 3} {B : Mask n d}
    {W : Finset (Bool × Fin n)} {P : Law (Pairing n 3)} {A w : ℝ}

def count (F : Prescription n 3) (W : Finset (Bool × Fin n)) (x y : Port n)
    (u v : ℕ) (p : Pairing n 3) :=
  (((family F W x y u v).image (code x y)).filter (fun z => Fits z p)).card

theorem unroll (F : Prescription n 3) (W : Finset (Bool × Fin n)) (x y : Port n)
    (u v : ℕ) (p : Pairing n 3) :
    (count F W x y u v p : ℝ) = ∑ i ∈ family F W x y u v, present (code x y i) p := by
  have hh : Set.InjOn (code x y) (family F W x y u v) := by
    intro i hi j hj he
    obtain ⟨hi',hl,_⟩ := mem_filter.mp hi
    obtain ⟨hj',hl',_⟩ := mem_filter.mp hj
    obtain ⟨hi₁,hi₂⟩ := length_pair hi'
    obtain ⟨hj₁,hj₂⟩ := length_pair hj'
    have ht := path_injective hl hl' (hi₁.trans hj₁.symm) (hi₂.trans hj₂.symm) he
    exact Prod.ext ht.1 ht.2
  have he : ∑ z ∈ (family F W x y u v).image (code x y), present z p =
      ∑ i ∈ family F W x y u v, present (code x y i) p :=
    by rw [sum_image hh]
  rw [← he]
  simp [present,count]

theorem occurrences (hP : Blocks P A)
    (F : Prescription n 3) (W : Finset (Bool × Fin n)) (x y : Port n) (u v : ℕ) :
    prob P F * refreshed P F (fun p => (count F W x y u v p : ℝ)) =
      ∑ i ∈ family F W x y u v, prob P (F ++ code x y i) ∧
    prob P F * refreshed P F (fun p => (count F W x y u v p : ℝ)^2) =
      ∑ i ∈ family F W x y u v, ∑ j ∈ family F W x y u v,
        prob P (F ++ (code x y i ++ code x y j)) := by
  unfold refreshed
  constructor
  · rw [← force_condition hP F (fun p => (count F W x y u v p:ℝ))]
    change _ = ∑ i ∈ family F W x y u v, expectation P (present (F ++ code x y i))
    simp only [expectation,unroll,present_join]
    rw [sum_comm (s := family F W x y u v)]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : Fits F p
    · simp only [present,if_pos hp,one_mul,mul_sum]
    · simp [present,hp]
  · rw [← force_condition hP F (fun p => (count F W x y u v p:ℝ)^2)]
    let I := family F W x y u v
    let f := fun i => present (code x y i)
    have he (p : Pairing n 3) : (count F W x y u v p : ℝ)^2 =
        ∑ i ∈ I, ∑ j ∈ I, f i p * f j p := by
      simp only [unroll,sq,f,I,← mul_sum,← sum_mul]
    change _ = ∑ i ∈ I, ∑ j ∈ I, expectation P (present (F ++ (code x y i ++ code x y j)))
    simp only [expectation,he,present_join]
    conv_rhs =>
      arg 2
      ext i
      rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : Fits F p <;> simp [present,hp,mul_sum,f]

theorem word_length {i : Duo n} (hi : i ∈ family F W x y u v) :
    (sources (code x y i)).card ≤ u+v+1 := by
  obtain ⟨ha,hb⟩ := length_pair (mem_filter.mp hi).1
  have hl : (code x y i).length = u+v+1 := by
    simp only [code,path,bridge,List.map_append,List.length_append,edge_len,ha,hb]
    simp [Nat.add_assoc]
  refine le_trans (b := ((code x y i).map Prod.fst).length) ?_ ?_
  · unfold sources; apply List.toFinset_card_le
  rw [List.length_map,hl]

theorem moment_sandwich (hA : 0 ≤ A) (hn : 0 < n)
    (hw : ∀ p, P.mass p = if ∀ i, B.right (p i) = B.left i then w else 0)
    (hv : Noise.large B.right A) (hk : (sources F).card + 2*(u+v+1) ≤ k)
    (ha : A*k ≤ (n:ℝ)) (hf : k*(A/n*k) ≤ (1:ℝ)/2)
    (hp : 0 < prob P F) (W : Finset (Bool × Fin n)) (x y : Port n) :
    (1-k*(A/n*k)) * oneWord B F W x y u v ≤
      refreshed P F (fun p => (count F W x y u v p : ℝ)) ∧
    refreshed P F (fun p => (count F W x y u v p : ℝ)^2) ≤
      (1+2*(k*(A/n*k))) * twoWords B F W x y u v := by
  have hP : Blocks P A := ⟨d,B.left,B.right,w,hv,hw⟩
  obtain ⟨h₁,h₂⟩ := occurrences hP F W x y u v
  constructor
  · apply le_of_mul_le_mul_left _ hp
    rw [h₁,mul_left_comm (prob P F)]
    simp only [oneWord,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hi' : (sources (F ++ code x y i)).card ≤ k := by
      rw [sources_append]
      apply (card_union_le _ _).trans
      have hh := word_length hi
      omega
    exact (price_bound hA hn hw hv hi' ha hf).1
  · apply le_of_mul_le_mul_left _ hp
    rw [h₂,mul_left_comm (prob P F)]
    simp only [twoWords,mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    have hi' : (sources (F ++ (code x y i ++ code x y j))).card ≤ k := by
      rw [sources_append,sources_append]
      refine (card_union_le _ _).trans ((Nat.add_le_add le_rfl (card_union_le _ _)).trans ?_)
      have hl := word_length hi
      have hr := word_length hj
      omega
    exact (price_bound hA hn hw hv hi' ha hf).2

end Route
end Virial.RandomMatching.Connected
