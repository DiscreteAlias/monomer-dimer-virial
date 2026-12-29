import Virial.RandomNoiseDrift

/-! Unconditional Poisson approximation for the canonical noisy lift with fixed retention strictly between zero and one. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Bass
variable {r n d N : ℕ} {a A : ℝ} {F : Base r} {l : Filter ℕ}

theorem margins {P : Law (Pairing n r)} {u v : Stub n r → Fin d}
    (hd : 3 ≤ r) (ha : 0 ≤ a) (hu : a ≤ 1) (hA : 0 < A) (hn : 0 < n)
    (hz : 1 ≤ tolerance n) (ht : A*tolerance n ≤ n) (hp : 4 ≤ A*(1-a))
    (hm : 4*(n:ℝ) ≤ A*(a*N)) (law : Uniform P u v N) :
    Margin u a A (tolerance n) ∧ Margin v a A (tolerance n) := by
  have hv (i : Fin d) (hi : 0 < pop v i) : 4*(n:ℝ) ≤ A*(a*pop v i) := by
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.cast_pos.mp hi)
    rw [← (mem_filter.mp hy).2,pop,law.card]
    exact hm
  obtain ⟨p,h⟩ := atom P
  have he := pop_balance (law.support h.ne')
  refine ⟨⟨ha,hu,hA,hn,hd,hz,ht,hp,?_⟩,⟨ha,hu,hA,hn,hd,hz,ht,hp,hv⟩⟩
  intro i
  rw [he]
  exact hv i

def typesCount (F : Base r) := Fintype.card (Fin F.order × Fin F.order)

theorem scale_exists (F : Base r) (ha : 0 < a) (hu : a < 1) :
    ∃ A : ℝ, 0 < A ∧ 4 ≤ A*(1-a) ∧ 2*F.order ≤ A*a ∧
      (Fintype.card F.graph.Dart:ℝ) ≤ A ∧ ((typesCount F:ℝ)+1)*r ≤ A := by
  let b := (4:ℝ)/(1-a)
  let c := 2*(F.order:ℝ)/a
  let d := (Fintype.card F.graph.Dart:ℝ)
  let e := ((typesCount F:ℝ)+1)*r
  let A := 1+b+c+d+e
  have ht := sub_pos.mpr hu
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have he : 0 ≤ e := by unfold e; positivity
  refine ⟨A,by unfold A; positivity,(div_le_iff₀ ht).mp ?_,(div_le_iff₀ ha).mp ?_,?_,?_⟩
  · change b ≤ A
    unfold A; linarith
  · change c ≤ A
    unfold A; linarith
  · change d ≤ A
    unfold A; linarith
  · change e ≤ A
    unfold A; linarith

theorem interior_means (hd : 3 ≤ r) (hl : l ≤ atTop) (ha : 0 < a) (hu : a < 1)
    (hF : ∀ᶠ n in l, admissible F n) :
    MeanControl F hd ha.le hu.le l := by
  haveI : NeZero r := ⟨by omega⟩
  obtain ⟨A,hA,hp,hN,hc,hdim⟩ := scale_exists F ha hu
  let d := typesCount F
  refine ⟨A,width r A,hA.le,width_pos r hA.le,allowance d r A,omission d,
    (allowance_zero _ _ _).mono_left hl,(omission_zero _).mono_left hl,?_⟩
  have he : ∀ᶠ n : ℕ in l, envelope r A ^ 168 ≤ (n:ℝ) :=
    (cast_top.mono_left hl).eventually (eventually_ge_atTop _)
  filter_upwards [hF,he,(eventually_ge_atTop 4).filter_mono hl] with n hn hsize hn'
  let C := chartAt F hd hn
  let N := hn.choose
  have ht : 2*(n:ℝ) = F.order*(N:ℝ) := by exact_mod_cast hn.choose_spec
  have hm : 4*(n:ℝ) ≤ A*(a*N) := by
    linarith only [ht,mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg N)]
  have hs : 2*(n:ℝ) ≤ A*N := by
    have hx := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (Nat.cast_nonneg N) hu.le) hA.le
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [canonical,dif_pos hn]
  have hq := amp_nonneg d r hA.le
  have hr : 0 ≤ root8 n := Real.sqrt_nonneg _
  refine ⟨d,N,C.source,C.target,C.uniform,by unfold allowance; positivity,?_⟩
  intro m _ hw p hmass
  obtain ⟨b,hg,hz,hz'⟩ := window hA.le rfl hsize hw
  obtain ⟨h₁,h₂⟩ := margins hd ha.le hu.le hA (by omega) hz' hz hp hm C.uniform
  apply masks_bound hd ha.le hu.le hn' b hg hdim C.uniform hmass hs hc
    (fun i => ⟨C.ports.census C.uniform _⟩) _ _ h₁ h₂
  · intro x y he ht'
    exact C.source_inj ht' (by rw [he])
  · intro x y he ht'
    exact C.target_inj ht' (by rw [he])

theorem forward_interior (hd : 3 ≤ r) (hl : l ≤ atTop) (ha : 0 < a) (hu : a < 1)
    (hF : ∀ᶠ n in l, admissible F n) :
    Forward F hd ha.le hu.le l :=
  forward_of_means hd hl ha.le hu.le (interior_means hd hl ha hu hF)

end Virial.RandomMatching.Inverse.Noise
