import Virial.RandomVirialPoisson

/-!
# Support of the finite virial maxima

Excluding parallel edges leaves a deterministic order-two term from
the pairing reference. At order four the Poisson count has a nonzero
coefficient and can force arbitrarily large values of the maximum.
These statements use only finite inventories.
-/

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Inventory
open Stein.Smoothing

variable {n r m : ℕ} {z : ℕ → ℝ}

def virialFloor (r : ℕ) : ℝ := ((r:ℝ)-1)^2 / ((r:ℝ)*(2*(r:ℝ)-1))

theorem virialFloor_pos (hr : 3 ≤ r) : 0 < virialFloor r := by
  have h : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < (r:ℝ)-1 := by linarith
  have hq : 0 < 2*(r:ℝ)-1 := by linarith
  unfold virialFloor
  positivity

theorem cycleTarget_two (hr : 3 ≤ r) (h : ∀ i, i ≤ 2 → z i = 0) :
    cycleTarget r z 2 = -(((r:ℝ)-1)^2 / (2*(r:ℝ)^2)) := by
  have h₁ : center r 1 = 0 := by simpa using center_odd hr 0
  have h₂ : center r 2 = ((r:ℝ)-1)^2 / 2 := by simpa using center_even hr 1
  rw [cycleTarget_congr (c := z) (d := fun _ => 0) (j := 2) r h]
  norm_num [cycleTarget,logPull,sum_range_succ,cycleLog,h₁,h₂]
  ring

theorem virial_two (hr : 3 ≤ r) (h : ∀ i, i ≤ 2 → z i = 0) :
    virialWeight r 2 * |cycleTarget r z 2| = virialFloor r := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < (r:ℝ) := by linarith
  have hq : 0 < 2*(r:ℝ)-1 := by linarith
  have he : 2 - 1/(r:ℝ) = (2*(r:ℝ)-1)/r := by field_simp
  rw [cycleTarget_two hr h,abs_neg,abs_of_nonneg (by positivity)]
  simp only [virialWeight,virialFloor,Nat.cast_ofNat,show (2:ℕ)-1 = 1 by decide,pow_one]
  rw [he]
  field_simp
  ring

theorem virialPrefix_two (hr : 3 ≤ r) (h : ∀ i, i ≤ 2 → z i = 0) :
    virialPrefix r 2 z = virialFloor r := by
  obtain ⟨j,hj,hj',he,_⟩ := orderMax_attained (le_refl 2)
    (fun i => virialWeight r i * |cycleTarget r z i|)
  rw [virialPrefix,he,show j = 2 by omega]
  exact virial_two hr h

theorem virialPrefix_floor (hr : 3 ≤ r) (hm : 2 ≤ m) (h : ∀ i, i ≤ 2 → z i = 0) :
    virialFloor r ≤ virialPrefix r m z := by
  obtain ⟨j,_,_,he,hmax⟩ := orderMax_attained hm
    (fun i => virialWeight r i * |cycleTarget r z i|)
  rw [virialPrefix,he,← virial_two hr h]
  exact hmax 2 le_rfl hm

theorem virialPrefix_floor_simple (hr : 3 ≤ r) (hm : 2 ≤ m)
    {p : Pairing n r} (hp : SimplePair p) :
    virialFloor r ≤ virialPrefix r m (circuitCount p) := by
  apply virialPrefix_floor hr hm
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact circuits_zero p
  · have he : circuits p 1 = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun s hs => ?_
      obtain ⟨hd,hc⟩ := mem_circuits.mp hs
      obtain ⟨x,hx⟩ := card_eq_one.mp hd
      rw [hx] at hc
      apply hc.1.1 x.1
      rw [filter_eq_self.mpr (by
        intro y hy
        rw [mem_singleton.mp hy]),card_singleton]
    rw [circuitCount,he,card_empty,Nat.cast_zero]
  · rw [circuitCount,(simple_iff_two p).mp hp,Nat.cast_zero]

theorem extend_zero_of_positive {v : Vector m} (h : 0 < poisson r m v)
    (i : ℕ) (hi : i < 4) : extend v i = 0 := by
  by_cases hm : i ≤ m
  · let j : Fin (m+1) := ⟨i,by omega⟩
    have hz : v j = 0 := by
      by_contra hn
      apply h.ne'
      unfold poisson productMass
      apply prod_eq_zero (mem_univ j)
      have he : parameter r j.val = 0 := by
        unfold parameter
        rw [if_neg (fun hh => (not_le.mpr hi) hh.1)]
      change mass (parameter r j.val) (v j) = 0
      rw [he,mass,zero_pow hn,zero_div,mul_zero]
    rw [extend,dif_pos hm]
    exact_mod_cast hz
  · rw [extend,dif_neg hm]

theorem virialPrefix_floor_poisson (hr : 3 ≤ r) (hm : 2 ≤ m)
    {v : Vector m} (h : 0 < poisson r m v) :
    virialFloor r ≤ virialPrefix r m (extend v) :=
  virialPrefix_floor hr hm (fun i hi => extend_zero_of_positive h i (by omega))

theorem virialPrefix_mem (r : ℕ) (hm : 2 ≤ m) (v : Vector m) :
    virialPrefix r m (extend v) ∈ virialAtoms r := by
  obtain ⟨j,_,hj,he,_⟩ := orderMax_attained hm
    (fun i => virialWeight r i * |cycleTarget r (extend v) i|)
  refine Set.mem_iUnion.mpr ⟨j,fun a => v ⟨a.val,by omega⟩,?_⟩
  rw [virialPrefix,he]
  unfold virialTerm
  refine congrArg (fun x : ℝ => virialWeight r j * |x|) ?_
  apply cycleTarget_congr
  intro i hi
  simp [extend,hi,hi.trans hj]

theorem virialPrefix_four (hr : 3 ≤ r) (M : ℝ) :
    ∃ b : ℕ, ∀ z : ℕ → ℝ, (∀ i, i < 4 → z i = 0) → (b:ℝ) ≤ z 4 →
      ∀ m, 4 ≤ m → M < virialPrefix r m z := by
  let d := fun _ : ℕ => (0:ℝ)
  let u := cycleTarget r d 4
  have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hw := virialWeight_pos hr (by decide : 2 ≤ 4)
  obtain ⟨b,hb⟩ := exists_nat_gt ((M / virialWeight r 4 - u) * (r:ℝ)^4)
  refine ⟨b,fun c h₀ h₄ m hm => ?_⟩
  obtain ⟨j,_,_,he,hmax⟩ := orderMax_attained (by omega : 2 ≤ m)
    (fun i => virialWeight r i * |cycleTarget r c i|)
  have ha := cycleTarget_top (c := c) (d := d) (k := 3) r
    (fun i hi => h₀ i (by omega))
  change cycleTarget r c 4 - u = (c 4 - 0) / (r:ℝ)^4 at ha
  rw [sub_zero] at ha
  rw [virialPrefix,he]
  refine lt_of_lt_of_le ?_ (hmax 4 (by decide) hm)
  rw [mul_comm,← div_lt_iff₀ hw]
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  have hl := (lt_div_iff₀ (pow_pos hp 4)).mpr (hb.trans_le h₄)
  linarith

theorem virialPrefix_unbounded (hr : 3 ≤ r) (M : ℝ) :
    ∃ v : Vector 4, 0 < poisson r 4 v ∧ M < virialPrefix r 4 (extend v) := by
  obtain ⟨b,hb⟩ := virialPrefix_four hr M
  let v : Vector 4 := fun i => if i.val = 4 then b else 0
  have hv : 0 < poisson r 4 v := by
    unfold poisson productMass
    refine prod_pos fun i _ => ?_
    by_cases hi : i.val = 4
    · have hp : 0 < parameter r i.val := by
        have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
        have hq : 0 < (r:ℝ)-1 := by linarith
        rw [hi,parameter,if_pos (show 4 ≤ 4 ∧ Even (4:ℕ) from ⟨le_refl _,⟨2,rfl⟩⟩)]
        positivity
      unfold mass
      positivity
    · simp only [v,if_neg hi,mass,pow_zero,Nat.factorial_zero,Nat.cast_one]
      positivity
  refine ⟨v,hv,hb (extend v) (extend_zero_of_positive hv) ?_ 4 le_rfl⟩
  simp [extend,v]

end Virial.RandomMatching.Inventory
