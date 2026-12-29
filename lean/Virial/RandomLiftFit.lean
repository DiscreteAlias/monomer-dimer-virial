import Virial.RandomLiftTraceInput
import Virial.RandomLiftRate

/-! A deterministic certificate of projected words implies the trace
estimate on the same logarithmic window as the Poisson approximation. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation Bass

variable {n r m k D N : ℕ} {P : Law (Pairing n r)} {A U : ℝ}
  {u v : Stub n r → Fin D} {F : Base r}

theorem length_two (F : Base r) : (tours F.graph 2).card = 0 := by
  apply card_eq_zero.mpr
  refine eq_empty_iff_forall_notMem.mpr fun a ha => ?_
  have hx := (mem_filter.mp ha).2
  have h₀ := hx 0
  have h₁ := hx 1
  rw [zero_add] at h₀
  rw [show (1:Fin 2) + 1 = 0 by decide] at h₁
  exact h₀.2 (SimpleGraph.Dart.ext _ _ (Prod.ext h₀.1 h₁.1.symm))

theorem rate_tours (hd : 3 ≤ r) (F : Base r) (i : ℕ) :
    (model hd F).rate i =
      ((tours F.graph (2*(i+1))).card:ℝ) / (2*((2*(i+1):ℕ):ℝ)) := by
  rw [model_formula,trace_tours]
  split
  · next h =>
      subst i
      change (0:ℝ) = ((tours F.graph 2).card:ℝ) / _
      rw [length_two,Nat.cast_zero,zero_div]
  · push_cast
    ring

theorem samples (b : Budget n r m A U) (hk : k ≤ 4*m) (hk' : 0 < k)
    (hA : 0 ≤ A) (hs : 2*(n:ℝ) ≤ A*N) :
    k ≤ N ∧ (k:ℝ)^2 / N ≤ 1/2 ∧ ((k:ℝ)^2 / N) * n ≤ U^3 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast b.hn
  have hN : 0 < (N:ℝ) := by
    by_contra! hh
    linarith [mul_nonpos_of_nonneg_of_nonpos hA hh]
  have hu := b.pos
  have ht : ((k:ℝ)^2 / N) * n ≤ U^3 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hN]
    have he : (n:ℝ) ≤ U*N := by linarith [mul_le_mul_of_nonneg_right b.types hN.le]
    have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg k) (b.size_le _ hk) 2
    refine (mul_le_mul h₁ he hn.le (sq_nonneg _)).trans_eq ?_
    ring
  have hh : (k:ℝ)^2 / N ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ hn
    have h₁ := mul_le_mul_of_nonneg_right b.two (by positivity : 0 ≤ U^3)
    linarith [show U * U ^ 3 ≤ U ^ 8 by
      rw [← pow_succ']; exact pow_le_pow_right₀ b.one (by decide), b.fits]
  refine ⟨?_,hh,ht⟩
  rw [div_le_iff₀ hN] at hh
  exact_mod_cast (show (k:ℝ) ≤ N by nlinarith [show (1:ℝ) ≤ k by exact_mod_cast hk'])


def Traced (F : Base r) (u v : Stub n r → Fin D) (N : ℕ) :=
  ∀ i : ℕ, Nonempty (Census u v N (2*(i+1)) (tours F.graph (2*(i+1))))

theorem fit_drift (hd : 3 ≤ r) (b : Budget n r m A U) (h : Uniform P u v N)
    (hA : 0 ≤ A) (hs : 2*(n:ℝ) ≤ A*N) (hg : (Fintype.card F.graph.Dart:ℝ) ≤ A)
    (hc : Traced F u v N) :
    drift P (model hd F) m ≤ 2*U^7 / n := by
  have hu := b.pos
  have hn : 0 < (n:ℝ) := by exact_mod_cast b.hn
  have hP := h.blocks hs
  have hm (i : Fin m) : |(model hd F).rate i - mean P i| ≤ 2*U^4/n := by
    let j := 2*(i.val+1)
    have hj : j ≤ 4*m := (len_le i).trans (by omega)
    have hj' : 0 < j := len_pos i
    obtain ⟨hk,hk',he⟩ := samples b hj hj' hA hs
    obtain ⟨C⟩ := hc i.val
    have ht : ((tours F.graph j).card:ℝ) ≤ U := by
      have h₁ : ((tours F.graph j).card:ℝ) ≤ (Fintype.card F.graph.Dart:ℝ)^j := by
        exact_mod_cast (show (tours F.graph j).card ≤ (Fintype.card F.graph.Dart)^j by
          simpa only [Fintype.card_fun,Fintype.card_fin] using card_le_univ (tours F.graph j))
      have h₂ : A ≤ base r A := by
        have hv : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
        have hw := one_le_mul_of_one_le_of_one_le hv hv
        unfold base
        linarith [le_mul_of_one_le_left hA hw]
      exact h₁.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (hg.trans h₂) _).trans
        ((pow_le_pow_right₀ (one_base r hA) hj).trans b.grow))
    rw [rate_tours,← exact_rate hP]
    refine (mean_error C h hj' hk hk').trans ?_
    rw [le_div_iff₀ hn]
    change 2 * ((j:ℝ)^2 / N) * (tours F.graph j).card * n ≤ 2*U^4
    linarith [mul_le_mul he ht (Nat.cast_nonneg _) (by positivity)]
  unfold drift
  refine (sum_le_sum (s := univ) (fun i _ => hm i)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hn.le
  have ht := b.size_le m (by omega)
  linarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ U^4),
    pow_le_pow_right₀ b.one (by decide : 5 ≤ 7)]

structure Certified (F : Base r) (P : Law (Pairing n r)) (A : ℝ) : Prop where
  large : (Fintype.card F.graph.Dart:ℝ) ≤ A
  data : ∃ (N D : ℕ) (u v : Stub n r → Fin D),
    Uniform P u v N ∧ Separated u v ∧ 2*(n:ℝ) ≤ A*N ∧ Traced F u v N

theorem Certified.approximation (h : Certified F P A) (hd : 3 ≤ r)
    (hn : envelope r A ^ 42 ≤ (n:ℝ)) (hm : 2*(m:ℝ) ≤ radius r A * Real.log n) :
    eventMass P {p | ¬ CleanSimple p m} ≤ 2*slack n ∧
    NearLaw P (fun p => inventory p m) (productLaw (model hd F) m) (2*slack n) := by
  obtain ⟨N,D,u,v,hu,hsep,hs,hc⟩ := h.data
  have hA := (Nat.cast_nonneg _).trans h.large
  obtain ⟨b,hb⟩ := window_budget hA rfl hn hm
  have hsimple : simple P := fun _ hp => hu.simplePair hsep hp
  obtain ⟨he,hq⟩ := finite_clean_poisson b hA (hu.blocks hs) hsimple (model hd F)
  have ht := fit_drift hd b hu hA hs h.large hc
  unfold slack
  constructor
  · linarith [show 0 ≤ 28 / Real.sqrt n by positivity]
  intro E
  refine (hq E).trans ?_
  have h₁ : 0 ≤ (envelope r A ^ (4*m+1))^7 / (n:ℝ) := by
    have hh := b.pos
    positivity
  simp only [mul_div_assoc] at ht hb ⊢
  linarith


theorem certified_cover {l : Filter ℕ} {law : (n : ℕ) → Law (Pairing n r)} (hl : l ≤ atTop)
    (hd : 3 ≤ r) (hA : 0 ≤ A) (hp : ∀ᶠ n in l, Certified F (law n) A) :
    CoverInput law (model hd F) l := by
  refine ⟨⟨A,hA,?_⟩,_,radius_pos r hA,fun n => 2*slack n,?_,?_⟩
  · filter_upwards [hp] with n h
    obtain ⟨N,D,u,v,hu,_,hs,_⟩ := h.data
    exact hu.blocks hs
  · simpa using (slack_zero.mono_left hl).const_mul 2
  · have hn : ∀ᶠ n : ℕ in l, envelope r A ^ 42 ≤ (n:ℝ) :=
      (cast_top.mono_left hl).eventually (eventually_ge_atTop _)
    filter_upwards [hp,hn] with n hp' hn'
    exact fun _ hm => hp'.approximation hd hn' hm

end Virial.RandomMatching.Inverse.Lift
