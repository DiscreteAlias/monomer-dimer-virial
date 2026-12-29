import Virial.RandomNoiseMask
import Virial.RandomNoiseTurns
import Virial.RandomNoiseWeight

/-! Covariance of two local survival indicators under deletion without
replacement. Supports of size one or two suffice for block and turn counts. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r : ℕ} {a : ℝ}

def marks (n r : ℕ) {a : ℝ} (ha : 0 ≤ a) :=
  deletions n r _ (removed_le n r ha)

def bit (s D : EdgeSet n r) : ℝ := if Disjoint D s then 1 else 0

def fluct (a : ℝ) (s D : EdgeSet n r) : ℝ := bit s D - a^s.card

theorem bit_mean (ha : 0 ≤ a) (s : EdgeSet n r) :
    expectation (marks n r ha) (bit s) = chance (n*r) (removed n r a) s.card := by
  rw [← safe_probability (removed_le n r ha),exp_eq]
  apply congrArg (expectation (marks n r ha))
  funext D
  by_cases h : Disjoint D s <;> simp [safe,bit,h]

theorem fluct_bound (ha : 0 ≤ a) (hu : a ≤ 1) (s D : EdgeSet n r) :
    |fluct a s D| ≤ 1 := by
  have h := pow_le_one₀ ha hu (n := s.card)
  unfold fluct bit
  rw [abs_le]
  split <;> constructor <;> linarith [pow_nonneg ha s.card]

theorem disjoint_mean (ha : 0 ≤ a) (hu : a ≤ 1) (hr : 3 ≤ r) (hn : 4 ≤ n)
    {s t : EdgeSet n r} (hs : s.card ≤ 2) (ht : t.card ≤ 2) (hd : Disjoint s t) :
    expectation (marks n r ha) (fun D => fluct a s D * fluct a t D) ≤ 40/(n:ℝ) := by
  let P := marks n r ha
  have he : expectation P (fun D => fluct a s D * fluct a t D) =
      expectation P (bit (s ∪ t)) - expectation P (bit s) * a^t.card -
      expectation P (bit t) * a^s.card + a^(s.card+t.card) := by
    have he (D) : bit (s ∪ t) D = bit s D * bit t D := by
      by_cases hx : Disjoint D s <;> by_cases hy : Disjoint D t <;>
        simp [bit,Finset.disjoint_union_right,hx,hy]
    have ht' : a^(s.card+t.card) = ∑ D, P.mass D * a^(s.card+t.card) := by
      rw [← sum_mul,Lift.total,one_mul]
    rw [expectation,expectation,expectation,expectation,ht',sum_mul,sum_mul,← sum_sub_distrib,
      ← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun D _ => ?_
    rw [he,fluct,fluct,pow_add]; ring
  unfold P at he
  rw [he,bit_mean,bit_mean,bit_mean,card_union_of_disjoint hd]
  have h₁ := (abs_le.mp (chance_error ha hu hr hn (j := s.card+t.card) (by omega))).2
  have h₂ := (abs_le.mp (chance_error ha hu hr hn (j := s.card) (by omega)))
  have h₃ := (abs_le.mp (chance_error ha hu hr hn (j := t.card) (by omega))).1
  have h₄ : (s.card:ℝ) ≤ 2 := by exact_mod_cast hs
  have h₅ : (t.card:ℝ) ≤ 2 := by exact_mod_cast ht
  have h₆ := mul_le_mul_of_nonneg_right h₂.1 (pow_nonneg ha t.card)
  have h₇ := mul_le_mul_of_nonneg_right h₃ (pow_nonneg ha s.card)
  rw [pow_add] at h₁ ⊢
  push_cast at h₁
  have hx : 0 ≤ 5/(n:ℝ) := by positivity
  have hy : (40:ℝ)/n = 8*(5/n) := by ring
  rw [hy]
  linarith [mul_le_mul_of_nonneg_right h₄ hx,mul_le_mul_of_nonneg_right h₅ hx,
    mul_le_mul_of_nonneg_left (pow_le_one₀ ha hu (n := t.card))
      (mul_nonneg (Nat.cast_nonneg s.card) hx),
    mul_le_mul_of_nonneg_left (pow_le_one₀ ha hu (n := s.card))
      (mul_nonneg (Nat.cast_nonneg t.card) hx)]

theorem cross_mean (ha : 0 ≤ a) (hu : a ≤ 1) (s t : EdgeSet n r) :
    expectation (marks n r ha) (fun D => fluct a s D * fluct a t D) ≤ 1 := by
  apply avg_le
  intro D _
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_one₀ (fluct_bound ha hu _ _) (abs_nonneg _) (fluct_bound ha hu _ _)

end Virial.RandomMatching.Inverse.Noise
end

/-! A second moment for a family of tests with bounded local dependence.
The family can be transported by any initial pairing. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r : ℕ} {a C : ℝ} {I : Type}

def deviation (s : Finset I) (U : I → EdgeSet n r) (a : ℝ) (D : EdgeSet n r) :=
  ∑ i ∈ s, fluct a (U i) D

structure LocalFamily (s : Finset I) (U : I → EdgeSet n r) (C : ℝ) : Prop where
  card : (s.card:ℝ) ≤ C*n
  size : ∀ i ∈ s, (U i).card ≤ 2
  contact : ∀ i ∈ s, ((s.filter fun j => ¬ Disjoint (U i) (U j)).card:ℝ) ≤ C

variable {s : Finset I} {U : I → EdgeSet n r}

theorem second_moment (ha : 0 ≤ a) (hu : a ≤ 1) (hr : 3 ≤ r) (hn : 4 ≤ n)
    (hc : 0 ≤ C) (H : LocalFamily s U C) :
    expectation (marks n r ha) (fun D => deviation s U a D ^ 2) ≤ 41*C^2*n := by
  let P := marks n r ha
  let B := fun i j => expectation P (fun D => fluct a (U i) D * fluct a (U j) D)
  have he : expectation P (fun D => deviation s U a D ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, B i j := by
    simp only [expectation,deviation,B,sq,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by rw [mul_comm (fluct _ _ _) (fluct _ _ _)]
  rw [he]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h (i : I) (hi : i ∈ s) : ∑ j ∈ s, B i j ≤ 41*C := by
    refine le_trans (b := ∑ j ∈ s, ((if ¬ Disjoint (U i) (U j) then (1:ℝ) else 0)
      + 40/n)) ?_ ?_
    · refine sum_le_sum fun j hj => ?_
      split
      · exact (cross_mean ha hu _ _).trans (le_add_of_nonneg_right (by positivity))
      · next he' =>
        rw [zero_add]
        exact disjoint_mean ha hu hr hn (H.size i hi) (H.size j hj) (not_not.mp he')
    · rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
      have ht : (s.card:ℝ)*(40/n) ≤ C*40 := by
        rw [← mul_div_assoc,div_le_iff₀ hn']
        linarith [H.card]
      linarith [H.contact i hi]
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right H.card hc]

theorem deviation_probability (ha : 0 ≤ a) (hu : a ≤ 1) (hr : 3 ≤ r) (hn : 4 ≤ n)
    (hc : 0 ≤ C) (H : LocalFamily s U C) {z : ℝ} (hz : 0 < z) :
    eventMass (marks n r ha) {D | z < |deviation s U a D|} ≤ 41*C^2*n/z^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hz),eventMass,tsum_fintype,sum_mul]
  refine le_trans (sum_le_sum ?_) (second_moment ha hu hr hn hc H)
  intro D _
  by_cases h : D ∈ {D | z < |deviation s U a D|}
  · rw [Set.indicator_of_mem h]
    apply mul_le_mul_of_nonneg_left _ (Law.nonneg _ _)
    have hx : z < |deviation s U a D| := h
    exact (pow_le_pow_left₀ hz.le hx.le 2).trans_eq (sq_abs _)
  · rw [Set.indicator_of_notMem h,zero_mul]
    exact mul_nonneg (Law.nonneg _ _) (sq_nonneg _)

end Virial.RandomMatching.Inverse.Noise
end

/-! Each original edge type is present at most once per row. Both endpoints
can be handled by pulling the mask back along a bijection. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r d : ℕ} {u : Stub n r → Fin d}

def separated (u : Stub n r → Fin d) :=
  ∀ x y, x.1 = y.1 → u x = u y → x = y

def group (u : Stub n r → Fin d) (i : Fin d) :=
  univ.filter fun x => u x = i

def jointGroup (u : Stub n r → Fin d) (i j : Fin d) :=
  univ.filter fun x : Turn n r => u (enter x) = i ∧ u (leave x) = j

def markedPort (σ : Pairing n r) (x : Stub n r) : EdgeSet n r := {σ x}
def markedTurn (σ : Pairing n r) (x : Turn n r) : EdgeSet n r :=
  {σ (enter x), σ (leave x)}

theorem isolated {I : Type} {s : Finset I} {f : I → Fin n} {U : I → EdgeSet n r}
    (hf : Set.InjOn f s) (hn : 0 < n) (hu : ∀ i ∈ s, (U i).card ≤ 2)
    (h : ∀ i j, ¬Disjoint (U i) (U j) → f i = f j) :
    LocalFamily s U 1 := by
  constructor
  · rw [one_mul]
    have ht := card_le_univ (s.image f)
    rw [card_image_of_injOn hf,Fintype.card_fin] at ht
    exact_mod_cast ht
  · exact hu
  intro i hi
  have ht : (s.filter fun j => ¬Disjoint (U i) (U j)) ⊆ {i} := by
    intro j hj
    obtain ⟨hj,hx⟩ := mem_filter.mp hj
    rw [mem_singleton]
    exact hf hj hi (h _ _ hx).symm
  exact_mod_cast (card_le_card ht).trans_eq (card_singleton i)

theorem site_family (ht : separated u) (hn : 0 < n) (σ : Pairing n r) (i : Fin d) :
    LocalFamily (group u i) (markedPort σ) 1 := by
  refine isolated (f := Prod.fst) ?inj hn ?size ?contact
  case size => intro x _; simp [markedPort]
  case contact =>
    intro x y h
    have he : x = y := by simpa [markedPort] using h
    rw [he]
  case inj =>
    intro x hx y hy he
    exact ht x y he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem turn_family (ht : separated u) (hn : 0 < n) (σ : Pairing n r) (i j : Fin d) :
    LocalFamily (jointGroup u i j) (markedTurn σ) 1 := by
  refine isolated (f := Prod.fst) ?inj hn ?size ?contact
  case size =>
    intro x _
    simp [markedTurn,enter_ne x]
  case contact =>
    intro x y h
    obtain ⟨z,hz,hw⟩ := not_disjoint_iff.mp h
    simp only [markedTurn,mem_insert,mem_singleton] at hz hw
    rcases hz with rfl|rfl <;> rcases hw with e|e <;> exact congrArg (fun z : Stub n r => z.1) (σ.injective e)
  case inj =>
    intro x hx y hy he
    obtain ⟨ha,hb⟩ := (mem_filter.mp hx).2
    obtain ⟨hc,hd⟩ := (mem_filter.mp hy).2
    have h₁ := ht (enter x) (enter y) he (ha.trans hc.symm)
    have h₂ := ht (leave x) (leave y) he (hb.trans hd.symm)
    exact Prod.ext he (Subtype.ext (Prod.ext (congrArg (fun z : Stub n r => z.2) h₁) (congrArg (fun z : Stub n r => z.2) h₂)))

end Virial.RandomMatching.Inverse.Noise
end

/-! Finite estimates for the deletion mask on one side. A mark can be read
at a right stub by transporting it through the inverse pairing. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r d : ℕ} {u : Stub n r → Fin d} {a z : ℝ}

theorem zero_ne_next (i : Fin d) : (0 : Fin (d+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm

def incidence (u : Stub n r → Fin d) (i j : Fin d) : ℝ := (jointGroup u i j).card

def markLabel (u : Stub n r → Fin d) (σ : Pairing n r) (D : EdgeSet n r) (x : Stub n r) :
    Fin (d+1) := if σ x ∈ D then 0 else (u x).succ

structure Accurate (u : Stub n r → Fin d) (σ : Pairing n r) (D : EdgeSet n r)
    (a z : ℝ) : Prop where
  singles : ∀ i : Fin d, |pop (markLabel u σ D) i.succ - a * pop u i| ≤ z
  pairs : ∀ i j : Fin d, |incidence (markLabel u σ D) i.succ j.succ - a^2 * incidence u i j| ≤ z

theorem port_error (u : Stub n r → Fin d) (σ : Pairing n r) (D : EdgeSet n r)
    (a : ℝ) (i : Fin d) :
    deviation (group u i) (markedPort σ) a D = pop (markLabel u σ D) i.succ - a * pop u i := by
  have he : (group u i).filter (fun x => Disjoint D (markedPort σ x)) =
      group (markLabel u σ D) i.succ := by
    ext x
    by_cases h : σ x ∈ D <;> simp [group,markedPort,markLabel,zero_ne_next,h]
  rw [deviation]
  simp only [fluct,bit,show ∀ x, (markedPort σ x).card = 1 by intro; simp [markedPort],
    pow_one,sum_sub_distrib,← sum_filter,he,sum_const,nsmul_eq_mul,mul_one]
  rw [mul_comm a]
  rfl

theorem turn_error (u : Stub n r → Fin d) (σ : Pairing n r) (D : EdgeSet n r)
    (a : ℝ) (i j : Fin d) :
    deviation (jointGroup u i j) (markedTurn σ) a D =
      incidence (markLabel u σ D) i.succ j.succ - a^2 * incidence u i j := by
  have he : (jointGroup u i j).filter (fun x => Disjoint D (markedTurn σ x)) =
      jointGroup (markLabel u σ D) i.succ j.succ := by
    ext x
    by_cases h : σ (enter x) ∈ D <;> by_cases g : σ (leave x) ∈ D <;>
      simp [jointGroup,markedTurn,markLabel,zero_ne_next,h,g]
  rw [deviation]
  have hc (x) : (markedTurn σ x).card = 2 := by simp [markedTurn,enter_ne x]
  simp only [fluct,bit,hc,sum_sub_distrib,← sum_filter,he,sum_const,nsmul_eq_mul,mul_one]
  rw [mul_comm (a^2)]
  rfl

theorem union_bound {Y X : Type} [Fintype Y] [Fintype X] (P : Law X)
    (E : Y → Set X) {b : ℝ} (h : ∀ i, eventMass P (E i) ≤ b) :
    eventMass P {x | ∃ i, x ∈ E i} ≤ Fintype.card Y * b := by
  have hh : ∑ i, eventMass P (E i) ≤ Fintype.card Y * b := by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => h i)
  refine le_trans ?_ hh
  simp only [eventMass,tsum_fintype]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have hn (i) (_ : i ∈ univ) : 0 ≤ (E i).indicator P.mass x := by
    by_cases he : x ∈ E i <;> simp [Set.indicator,he,P.nonneg]
  by_cases hx : x ∈ {x | ∃ i, x ∈ E i}
  · rw [Set.indicator_of_mem hx]
    obtain ⟨i,hi⟩ := hx
    exact (Set.indicator_of_mem hi P.mass).symm.le.trans (single_le_sum hn (mem_univ _))
  · rw [Set.indicator_of_notMem hx]; exact sum_nonneg hn

theorem accuracy (ha : 0 ≤ a) (hu : a ≤ 1) (hr : 3 ≤ r) (hn : 4 ≤ n) (hz : 0 < z)
    (ht : separated u) (σ : Pairing n r) :
    eventMass (marks n r ha) {D | ¬Accurate u σ D a z} ≤
      ((d:ℝ)+d*d)*(41*n/z^2) := by
  let site := fun i => {D | z < |deviation (group u i) (markedPort σ) a D|}
  let turn := fun p : Fin d × Fin d => {D |
    z < |deviation (jointGroup u p.1 p.2) (markedTurn σ) a D|}
  have h₁ := union_bound (marks n r ha) site (fun i => deviation_probability ha hu hr hn
    (by norm_num : (0:ℝ) ≤ 1) (site_family ht (by omega) σ i) hz)
  have h₂ := union_bound (marks n r ha) turn (fun p => deviation_probability ha hu hr hn
    (by norm_num : (0:ℝ) ≤ 1) (turn_family ht (by omega) σ p.1 p.2) hz)
  refine (error_union _ ?_).trans ((add_le_add h₁ h₂).trans_eq ?_)
  · intro D hd
    by_contra h
    apply hd
    constructor
    · intro i
      rw [← port_error]
      exact le_of_not_gt fun hh => h (Or.inl ⟨i,hh⟩)
    intro i j
    rw [← turn_error]
    exact le_of_not_gt fun hh => h (Or.inr ⟨(i,j),hh⟩)
  · simp only [Fintype.card_fin,Fintype.card_prod,Nat.cast_mul,one_pow,mul_one,add_mul]

end Virial.RandomMatching.Inverse.Noise
end

/-! Linear classes persist on accurate masks. Missing types remain absent. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

variable {n r d : ℕ} {u v : Stub n r → Fin d} {a A z : ℝ}
  {p σ : Pairing n r} {D : EdgeSet n r}

theorem pop_balance (h : ∀ x, v (p x) = u x) (i : Fin d) : pop u i = pop v i := by
  have he : (univ.filter fun x => u x = i).image p = univ.filter fun x => v x = i := by
    ext y
    obtain ⟨x,rfl⟩ := p.surjective y
    simp [p.injective.eq_iff,h]
  unfold pop
  rw [← he,card_image_of_injective _ p.injective]

theorem pop_mark_zero (u : Stub n r → Fin d) (σ : Pairing n r) (D : EdgeSet n r) :
    pop (markLabel u σ D) 0 = D.card := by
  have he : (univ.filter fun x => markLabel u σ D x = 0).image σ = D := by
    ext y
    obtain ⟨x,rfl⟩ := σ.surjective y
    by_cases hx : σ x ∈ D <;> simp [σ.injective.eq_iff,markLabel,zero_ne_next,hx]
  rw [pop,← card_image_of_injective _ σ.injective,he]

theorem pop_mark_le (u : Stub n r → Fin d) (σ : Pairing n r) (D : EdgeSet n r)
    (i : Fin d) : pop (markLabel u σ D) i.succ ≤ pop u i := by
  apply Nat.cast_le.mpr
  refine card_le_card fun x hx => ?_
  by_cases hh : σ x ∈ D <;> simp [markLabel,zero_ne_next,hh] at hx ⊢
  exact hx

structure Margin (u : Stub n r → Fin d) (a A z : ℝ) : Prop where
  retain : 0 ≤ a
  upper : a ≤ 1
  big : 0 < A
  base : 0 < n
  deg : 3 ≤ r
  unit : 1 ≤ z
  tol : A*z ≤ n
  pool : 4 ≤ A*(1-a)
  types : ∀ i, 0 < pop u i → 4*(n:ℝ) ≤ A*(a*pop u i)

structure Stable (u : Stub n r → Fin d) (σ : Pairing n r) (D : EdgeSet n r)
    (a A z : ℝ) : Prop extends Accurate u σ D a z, Margin u a A z where
  size : D.card = removed n r a

theorem Stable.error (h : Stable u σ D a A z) :
    |pop (markLabel u σ D) 0 - (1-a)*((n:ℝ)*r)| ≤ z := by
  rw [pop_mark_zero,h.size,abs_sub_comm,← Nat.cast_mul]
  obtain ⟨h₁,h₂⟩ := retention_error n r h.upper
  rw [abs_of_nonneg h₁]
  exact h₂.trans h.unit

theorem Stable.pool_size (h : Stable u σ D a A z) :
    2*(n:ℝ) ≤ A * pop (markLabel u σ D) 0 := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hr : (1:ℝ) ≤ r := Nat.one_le_cast.mpr (by have := h.deg; omega)
  have ht := (mul_le_mul_of_nonneg_right h.pool (mul_nonneg hn (Nat.cast_nonneg r))).trans
    (le_refl _)
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp h.error).1 h.big.le
  nlinarith [h.tol,mul_le_mul_of_nonneg_left hr hn]

theorem Stable.kept (h : Stable u σ D a A z) {i : Fin d} (hi : 0 < pop u i) :
    2*(n:ℝ) ≤ A * pop (markLabel u σ D) i.succ := by
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp (h.singles i)).1 h.big.le
  nlinarith [h.tol,h.types i hi,Nat.cast_nonneg (α := ℝ) n]

theorem Stable.absent (h : Stable u σ D a A z) (i : Fin d) :
    pop (markLabel u σ D) i.succ = 0 ↔ pop u i = 0 := by
  constructor
  · intro hi
    by_contra hj
    have hh := h.kept (lt_of_le_of_ne (show 0 ≤ pop u i from Nat.cast_nonneg _) (Ne.symm hj))
    have hn : (0:ℝ) < n := Nat.cast_pos.mpr h.base
    rw [hi,mul_zero] at hh
    linarith
  · intro hi
    exact le_antisymm ((pop_mark_le u σ D i).trans_eq hi) (Nat.cast_nonneg _)

theorem Stable.classes (h : Stable u σ D a A z) : large (markLabel u σ D) A := by
  intro x
  have hp := pop_pos (markLabel u σ D) x
  change 2*(n:ℝ) ≤ A * pop (markLabel u σ D) (markLabel u σ D x)
  generalize markLabel u σ D x = i at hp ⊢
  refine Fin.cases (fun _ => h.pool_size) (fun j hj => h.kept ?_) i hp
  exact lt_of_le_of_ne (Nat.cast_nonneg _) (fun he => hj.ne' ((h.absent j).mpr he.symm))

end Virial.RandomMatching.Inverse.Noise
end
