import Virial.RandomBicycleExposure
import Virial.RandomBicycleMasks

/-!
# Exponential moment of the coincident preimages

At retention 49/50 every coincident preimage saves a factor of 50 in
the nominal mask cost. A conditional estimate on a single fresh stub
can be iterated without assuming independence.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle
open Inverse.Estimation Inverse.Lift Inverse.Noise Stein Forcing

variable {n d b N k : ℕ} {u v : Inverse.Stub n d → Fin b} {P : Law (Pairing n d)}
  {G R : EdgeSet n d}

def hits (W R : EdgeSet n d) (p : Pairing n d) := (R.filter fun x => p x ∈ W).card

def tilted (q : Pairing n d) (G W R : EdgeSet n d) (p : Pairing n d) : ℝ :=
  if Fits (word q G) p then 50^(hits W R p) else 0

theorem tilted_reads (q : Pairing n d) (G W R : EdgeSet n d) :
    Reads (G ∪ R) (tilted q G W R) := by
  intro p z h
  have he : (R.filter fun x => p x ∈ W) = R.filter fun x => z x ∈ W :=
    filter_congr fun i hi => by rw [h _ (mem_union_right _ hi)]
  have hf : Fits (word q G) p ↔ Fits (word q G) z := by
    rw [word_fits_iff,word_fits_iff]
    exact forall_congr' fun x => forall_congr' fun hx => by rw [h _ (mem_union_left _ hx)]
  simp only [tilted,hits,hf,he]

theorem tilted_nonneg (q : Pairing n d) (G W R : EdgeSet n d) (p : Pairing n d) :
    0 ≤ tilted q G W R p := by unfold tilted; split <;> positivity

theorem tilted_step (q : Pairing n d) (G W : EdgeSet n d) {x : Inverse.Stub n d} (hx : x ∉ R)
    (p : Pairing n d) :
    tilted q G W (insert x R) p = tilted q G W R p + 49 * markedHit (tilted q G W R) W x p := by
  have hn : x ∉ R.filter (fun i => p i ∈ W) := fun h => hx (mem_filter.mp h).1
  by_cases h : p x ∈ W
  · simp only [markedHit,tilted,hits,filter_insert,if_pos h,card_insert_of_notMem hn,pow_succ]
    split <;> ring
  · simp [tilted,markedHit,hits,filter_insert,h]

theorem exponential_moment (h : Uniform P u v N) (q : Pairing n d) (W : EdgeSet n d)
    (hd : Disjoint G R) (hk : (G ∪ R).card ≤ k) (hk' : k < N) :
    expectation P (tilted q G W R) ≤
      (1 + 49*((W.card:ℝ)/(N-k:ℝ)))^R.card * Inverse.Lift.weight P q G := by
  have hpos : 0 < (N:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk')
  induction R using Finset.induction_on with
  | empty =>
    simp [expectation,tilted,hits,Inverse.Lift.weight,prob]
  | @insert x R hx ih =>
    have h1 : Disjoint G R := hd.mono_right (subset_insert _ _)
    have h2 : (G ∪ R).card ≤ k := (card_le_card
      (union_subset_union (Subset.rfl : G ⊆ G) (subset_insert x R))).trans hk
    have h3 : x ∉ G ∪ R := fun he =>
      disjoint_left.mp hd ((mem_union.mp he).resolve_right hx) (mem_insert_self _ _)
    have hu := exposure h (tilted_reads q G W R) (tilted_nonneg q G W R) h3 h2 hk' W
    have he : expectation P (tilted q G W (insert x R)) =
        expectation P (tilted q G W R) +
        49 * expectation P (markedHit (tilted q G W R) W x) := by
      unfold expectation
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun p _ => by rw [tilted_step q G W hx]; ring
    rw [he,card_insert_of_notMem hx,pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih h1 h2) (by positivity))
    linarith only [hu]

theorem hits_eq (q p : Pairing n d) (R : EdgeSet n d) :
    hits (R.image q) R p = (R ∩ R.image (q.trans p.symm)).card := by
  unfold hits
  congr 1
  ext x
  simp only [mem_filter,mem_inter,mem_image,Equiv.trans_apply]
  refine and_congr_right fun _ => exists_congr fun y => and_congr_right fun _ => ?_
  exact ⟨fun h => by rw [h,p.symm_apply_apply],
    fun h => by rw [← h,p.apply_symm_apply]⟩

theorem moment_error {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (hk : (k:ℝ)*x ≤ 1/2) :
    (1+x)^k ≤ 1 + 2*k*x := by
  have h0 : 0 < 1+x := by positivity
  have h₁ : x/(1+x) ≤ 1 := (div_le_iff₀ h0).mpr (by linarith)
  have h₂ : x/(1+x) ≤ x := (div_le_self hx (by linarith))
  have h₃ := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -(x/(1+x))) k
  rw [show 1 + -(x/(1+x)) = (1+x)⁻¹ by field_simp; ring,inv_pow] at h₃
  have h₄ : 1 - (k:ℝ)*x ≤ ((1+x)^k)⁻¹ := by
    linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg k)]
  have h₅ : (1 - (k:ℝ)*x) * (1+x)^k ≤ 1 :=
    (mul_le_mul_of_nonneg_right h₄ (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1 - (k:ℝ)*x)
  refine h₅.trans ?_
  nlinarith only [mul_nonneg (show 0 ≤ (k:ℝ)*x by positivity)
    (show 0 ≤ 1 - 2*((k:ℝ)*x) by linarith)]

/-- The correction to the retained prescription probability costs
at most 196 k²/N in relative error, uniformly in the end stubs. -/
theorem collision_cost (h : Uniform P u v N) (q : Pairing n d)
    (hd : Disjoint G R) (hk : (G ∪ R).card ≤ k) (hk' : 2*k < N)
    (hsmall : 196*(k:ℝ)^2 ≤ N) :
    expectation P (tilted q G (R.image q) R) ≤
      (1 + 196*(k:ℝ)^2/N) * Inverse.Lift.weight P q G := by
  have h1 : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h2 : 2*(k:ℝ) < N := by exact_mod_cast hk'
  have h3 : 0 < (N:ℝ)-k := by linarith
  have hr : R.card ≤ k := (card_le_card (subset_union_right : R ⊆ G ∪ R)).trans hk
  have h4 : (R.card:ℝ) ≤ k := by exact_mod_cast hr
  let x := 49*((R.card:ℝ)/(N-k:ℝ))
  have hx : 0 ≤ x := by unfold x; positivity
  have ht : (R.card:ℝ)*x ≤ 98*(k:ℝ)^2/N := by
    unfold x
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ h3 h1]
    have h5 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h4 2) h1.le
    have h6 := mul_le_mul_of_nonneg_left h2.le (sq_nonneg (k:ℝ))
    linarith only [h5,h6]
  have hh := exponential_moment h q (R.image q) hd hk (by omega)
  rw [card_image_of_injective _ q.injective] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (Inverse.Lift.nonneg P _))
  refine (moment_error hx R.card (ht.trans ((div_le_iff₀ h1).mpr (by linarith)))).trans ?_
  rw [show 1 + 2*(R.card:ℝ)*x = 1 + 2*((R.card:ℝ)*x) by ring]
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

/-- Form directly suitable for use with the fixed-size mask count.
This bound needs no lower bound on the probability of the retained part. -/
theorem collision_error (h : Uniform P u v N) (q : Pairing n d)
    (hd : Disjoint G R) (hk : (G ∪ R).card ≤ k) (hk' : 2*k < N)
    (hsmall : 196*(k:ℝ)^2 ≤ N) :
    |(expectation P fun p => if Fits (word q G) p then
      (50:ℝ)^(2*R.card - (forced p q R).card) else 0) - Inverse.Lift.weight P q G| ≤
      196*(k:ℝ)^2/N * Inverse.Lift.weight P q G := by
  have he (p : Pairing n d) : 2*R.card - (forced p q R).card = hits (R.image q) R p := by
    rw [hits_eq]
    have := forced_size p q R
    omega
  simp_rw [he]
  change |expectation P (tilted q G (R.image q) R) - Inverse.Lift.weight P q G| ≤ _
  have hl : Inverse.Lift.weight P q G ≤ expectation P (tilted q G (R.image q) R) := by
    refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg p)
    dsimp only
    unfold tilted
    split
    · exact one_le_pow₀ (by norm_num)
    · exact le_rfl
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith only [collision_cost h q hd hk hk' hsmall]

end Virial.RandomMatching.Bicycle
