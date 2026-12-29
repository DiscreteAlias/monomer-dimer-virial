import Virial.RandomNoiseThreshold

/-! A Poisson bound for mixtures of typed matchings, before any simplicity
restriction. It suffices to control class sizes and the conditional means. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r m : ℕ} {A ε δ : ℝ} {P : Law (Pairing n r)} {ρ : Means}

theorem block_bound (hA : 0 ≤ A) (hP : Blocks P A)
    (hn : envelope r A ^ 42 ≤ (n:ℝ)) (hm : 2*(m:ℝ) ≤ radius r A * Real.log n)
    (hd : drift P ρ m ≤ ε) :
    NearLaw P (fun p => counts p m) (productLaw ρ m) (2*ε + slack n) := by
  obtain ⟨b,hb⟩ := window_budget hA rfl hn hm
  have hh : 2*m ≤ 4*m := by omega
  have hx := hP.symmetry.image_bound b.hn hA (b.type_order hA hh)
  intro E
  refine (poisson_bound hP ρ m E).trans ((comparison_le hP hA hx (hh.trans b.order_le) ρ).trans
    ((cost_le b hA hP ρ).trans ?_))
  exact add_le_add (by linarith) hb

theorem mix_abs {X : Type} [Fintype X] (R : Law X) (K : X → Law (Pairing n r))
    (E : Set (Pairing n r)) (u : ℝ) :
    |eventMass (mix R K) E - u| ≤ expectation R (fun x => |eventMass (K x) E - u|) := by
  rw [mix_event,expectation,expectation]
  conv_lhs => rw [← one_mul u,← Lift.total R, sum_mul]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (R.nonneg _)]

theorem mix_good {X : Type} [Fintype X] (R : Law X) (K : X → Law (Pairing n r))
    (bad : Set X) (hε : 0 ≤ ε) (hb : eventMass R bad ≤ δ)
    (h : ∀ x, x ∉ bad → NearLaw (K x) (fun p => counts p m) (productLaw ρ m) ε) :
    NearLaw (mix R K) (fun p => counts p m) (productLaw ρ m) (δ + ε) := by
  intro E
  refine (mix_abs R K _ _).trans ?_
  refine le_trans ?_ (add_le_add hb (le_refl ε))
  rw [exp_eq,expectation,expectation]
  conv_rhs => rhs; rw [← one_mul ε,← Lift.total R,sum_mul]
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (R.nonneg _)
  split
  · apply le_trans _ (le_add_of_nonneg_right hε)
    exact abs_le.mpr ⟨by linarith [event_nonneg (K x) ((fun p => counts p m) ⁻¹' E),
        prob_le (productLaw ρ m) E],
      (sub_le_self _ (event_nonneg _ _)).trans (prob_le _ _)⟩
  · next hx => rw [zero_add]; exact h x hx E

variable {X : Type} [Fintype X] [DecidableEq X]

def large (f : Stub n r → X) (A : ℝ) :=
  ∀ x, 2*(n:ℝ) ≤ A * ((univ.filter fun z => f z = f x).card:ℝ)

theorem block_scatter {f : Stub n r → X} (p : Pairing n r) (h : large f A) :
    Blocks (scatter f p) A := by
  let e := Fintype.equivFin X
  let u := fun x => e (f x)
  let v := fun y => e (f (p.symm y))
  refine ⟨_,u,v,((fiber f p).card:ℝ)⁻¹,?_,?_⟩
  · intro y
    have he : (univ.filter fun z => v z = v y) =
        (univ.filter fun x => f x = f (p.symm y)).image p := by
      ext z
      simp only [mem_filter,mem_univ,true_and,mem_image,v,e.injective.eq_iff]
      exact ⟨fun hz => ⟨p.symm z,hz,p.apply_symm_apply z⟩,
        by rintro ⟨x,hx,rfl⟩; simpa using hx⟩
    rw [he,card_image_of_injective _ p.injective]
    exact h _
  · intro q
    have he : q ∈ fiber f p ↔ ∀ x, v (q x) = u x := by
      rw [mem_fiber]
      simp only [v,u,e.injective.eq_iff]
      exact ⟨fun h x => by simpa using (h (q x)).symm,
        fun h y => by simpa using (h (q.symm y)).symm⟩
    simp only [scatter,uniform,he]

theorem raw_pool {D N : ℕ} {u v : Stub n r → Fin D} (h : Uniform P u v N)
    (t : ℕ) (ht : t ≤ n*r) :
    raw P t ht = mix P (fun p => mix (deletions n r t ht) fun S => scatter (pooled u S) p) := by
  unfold raw
  simp_rw [pool_identity h]
  apply law_ext
  intro q
  simp only [mix,mul_sum, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun S _ => mul_left_comm _ _ _

end Virial.RandomMatching.Inverse.Noise
