import Virial.RandomNoiseTurns
import Virial.RandomNoiseWeight

/-! Every word with fresh vertices gives a circuit prescription and
a distinguished left stub. This representation is injective. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Stein Forcing
open scoped Fin.NatCast
variable {n r k : ℕ} [NeZero k]

variable {s t u v : Side n r k} {p : Pairing n r}

theorem same_turn {i : Fin k} (hs : fresh s) (he : slots s = slots t)
    (hx : enter (s i) = enter (t i)) : s i = t i := by
  have hh : leave (t i) ∈ slots s := by
    rw [he]; exact mem_slots.mpr ⟨i,Or.inr rfl⟩
  have hg := (row_unique hs hh (i := i) (congrArg (fun x : Stub n r => x.1) hx.symm)).resolve_left
    (fun h => enter_ne _ (hx.symm.trans h.symm))
  exact Prod.ext (congrArg (fun x : Stub n r => x.1) hx) (Subtype.ext (Prod.ext
    (congrArg (fun x : Stub n r => x.2) hx) (congrArg (fun x : Stub n r => x.2) hg.symm)))

theorem same_back {i : Fin k} (hs : fresh s) (he : slots s = slots t)
    (hx : leave (s i) = leave (t i)) : enter (s i) = enter (t i) := by
  have hh : enter (t i) ∈ slots s := by
    rw [he]; exact mem_slots.mpr ⟨i,Or.inl rfl⟩
  exact ((row_unique hs hh (i := i) (congrArg (fun x : Stub n r => x.1) hx.symm)).resolve_right
    (fun h => enter_ne _ (h.trans hx))).symm

theorem rooted (hs : fresh s) (ht : fresh t) (h : runs p s t) (h' : runs p u v)
    (he : slots s = slots u) (hx : enter (s 0) = enter (u 0)) : s = u ∧ t = v := by
  have he' : slots t = slots v := by rw [← runs_image h,← runs_image h',he]
  have next (i : Fin k) (hi : enter (s i) = enter (u i)) : t i = v i := by
    apply same_turn ht he'
    rw [← (h i).1,← (h' i).1,hi]
  have all (j : ℕ) : enter (s j) = enter (u j) := by
    induction j with
    | zero => simpa using hx
    | succ j ih =>
      rw [Nat.cast_succ]
      apply same_back hs he
      apply p.injective
      rw [(h _).2,(h' _).2,next j ih]
  have eq (i : Fin k) : enter (s i) = enter (u i) := by simpa using all i.val
  exact ⟨funext fun i => same_turn hs he (eq i),funext fun i => next i (eq i)⟩

def shift (k : ℕ) [NeZero k] : Equiv.Perm (Fin k ⊕ Fin k) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.addRight (1 : Fin k))

theorem feasible (hs : fresh s) (ht : fresh t) : ∃ p, runs p s t := by
  let f := fun _ : Stub n r => (0 : Fin 1)
  let h : (types f f).Nonempty := ⟨Equiv.refl _,typed.mpr (fun _ => rfl)⟩
  have hu : Uniform (flatLaw f f h) f f (n*r) :=
    ⟨fun y => by simp [f,Stub],_,fun _ => rfl⟩
  obtain ⟨p,_,hp⟩ := hu.complete (ends s ∘ shift k) (ends t)
    ((ends_inj hs).comp (shift k).injective) (ends_inj ht) (fun _ => rfl)
  exact ⟨p,fun i => ⟨hp (.inl i),hp (.inr i)⟩⟩

def realize (s t : Side n r k) : Pairing n r :=
  if h : fresh s ∧ fresh t then (feasible h.1 h.2).choose else Equiv.refl _

theorem realized (hs : fresh s) (ht : fresh t) : runs (realize s t) s t := by
  rw [realize,dif_pos (And.intro hs ht)]
  exact (feasible hs ht).choose_spec

def spec (s t : Side n r k) := word (realize s t) (slots s)

theorem fits_spec (hs : fresh s) (ht : fresh t) :
    Fits (spec s t) p ↔ runs p s t := by
  have h := realized hs ht
  rw [spec,word_fits_iff]
  constructor
  · intro H i
    exact ⟨(H _ (mem_slots.mpr ⟨i,Or.inl rfl⟩)).trans (h i).1,
      (H _ (mem_slots.mpr ⟨i+1,Or.inr rfl⟩)).trans (h i).2⟩
  · intro H x hx
    obtain ⟨i,rfl|rfl⟩ := mem_slots.mp hx
    · rw [(h i).1,(H i).1]
    · simpa using (H (i-1)).2.trans (h (i-1)).2.symm

theorem spec_inj (hs : fresh s) (ht : fresh t) (hu : fresh u) (hv : fresh v)
    (he : spec s t = spec u v) (hx : enter (s 0) = enter (u 0)) : s = u ∧ t = v := by
  have hf : Fits (spec u v) (realize s t) := by rw [← he]; exact word_self _ _
  have hw := congrArg keys he
  simp only [spec,keys_word] at hw
  exact rooted hs ht (realized hs ht) ((fits_spec hu hv).mp hf) hw hx

end Virial.RandomMatching.Inverse.Noise
end

/-! Counting rooted prescriptions. The known total prescription count
turns the injection into a bijection, without a separate extraction theorem. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Stein Forcing
open scoped Fin.NatCast
variable {n r k : ℕ} [NeZero k]

def available (n r k : ℕ) := univ.filter (fresh : Side n r k → Prop)

theorem slots_total (r : ℕ) : Fintype.card (Slots r) = r*(r-1) := by
  let e : Slots r ≃ Σ i : Fin r, {j : Fin r // i ≠ j} :=
    ⟨fun x => ⟨x.val.1,x.val.2,x.property⟩,fun x => ⟨(x.1,x.2.val),x.2.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  have h (i : Fin r) : Fintype.card {j : Fin r // i ≠ j} = r-1 := by
    rw [Fintype.card_subtype,show univ.filter (fun j : Fin r => i ≠ j) = univ.erase i by
      ext j; simp [ne_comm],card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  simp [Fintype.card_congr e,Fintype.card_sigma,h]

theorem available_card (n r k : ℕ) :
    (available n r k).card = n.descFactorial k * (r*(r-1))^k := by
  let e : {s : Side n r k // fresh s} ≃ (Fin k ↪ Fin n) × (Fin k → Slots r) :=
    ⟨fun s => (⟨fun i => (s.val i).1,s.property⟩,fun i => (s.val i).2),
      fun t => ⟨fun i => (t.1 i,t.2 i),t.1.injective⟩,fun _ => rfl,fun _ => rfl⟩
  have h := Fintype.card_congr e
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_embedding_eq,Fintype.card_fin,slots_total] at h
  rw [Fintype.card_subtype] at h
  exact h

def paths (n r k : ℕ) := available n r k ×ˢ available n r k
def patterns (n r k : ℕ) := circuitPatterns n r (2*k) (Fin.last (2*k))
def roots (n r k : ℕ) := (patterns n r k).sigma keys

theorem key_card {a : Prescription n r} (ha : a ∈ patterns n r k) : (keys a).card = 2*k := by
  obtain ⟨p,s,hs,rfl⟩ := mem_circuitPatterns.mp ha
  rw [keys_word]
  exact (mem_circuits.mp hs).1

theorem roots_card (hr : 3 ≤ r) :
    (paths n r k).card = (roots n r k).card := by
  have hk := NeZero.pos k
  have ht : (roots n r k).card = (patterns n r k).card * (2*k) := by
    rw [roots,card_sigma,sum_congr rfl (fun _ h => key_card h),sum_const,smul_eq_mul]
  rw [paths,card_product,available_card,ht]
  have h := cMean_exact hr hk (Fin.last (2*k)) rfl n
  rw [cMean_patterns_mul,Fin.val_last,center_even hr] at h
  change _ = (circuitPatterns n r (2*k) (Fin.last (2*k))).card * (2*k)
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_mul (circuitPatterns _ _ _ _).card,h]
  push_cast [Nat.cast_sub (by omega : 1 ≤ r)]
  rw [mul_pow, show 2*k = k*2 by omega,pow_mul,pow_mul]
  field_simp
  <;> ring

def root (w : Side n r k × Side n r k) :
    Σ _ : Prescription n r, Stub n r := ⟨spec w.1 w.2,enter (w.1 0)⟩

theorem mem_paths {s t : Side n r k} : (s,t) ∈ paths n r k ↔ fresh s ∧ fresh t := by
  simp [paths,available]

theorem root_inj : Set.InjOn root (paths n r k : Set (Side n r k × Side n r k)) := by
  rintro ⟨s,t⟩ h ⟨u,v⟩ h' he
  obtain ⟨hs,ht⟩ := mem_paths.mp h
  obtain ⟨hu,hv⟩ := mem_paths.mp h'
  have he₁ : spec s t = spec u v := congrArg Sigma.fst he
  have he₂ : enter (s 0) = enter (u 0) :=
    congrArg (fun z : Σ _ : Prescription n r, Stub n r => z.2) he
  obtain ⟨rfl,rfl⟩ := spec_inj hs ht hu hv he₁ he₂
  rfl

theorem root_image (hr : 3 ≤ r) : (paths n r k).image root = roots n r k := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨⟨s,t⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨hs,ht⟩ := mem_paths.mp h
    apply mem_sigma.mpr
    constructor
    · exact mem_circuitPatterns.mpr ⟨realize s t,slots s,mem_circuits.mpr
        ⟨slots_card hs,runs_circuit hs ht (realized hs ht)⟩,rfl⟩
    · change enter (s 0) ∈ keys (word (realize s t) (slots s))
      rw [keys_word]; exact mem_slots.mpr ⟨0,Or.inl rfl⟩
  · rw [card_image_of_injOn root_inj,roots_card hr]

theorem rooted_sum (hr : 3 ≤ r) (g : Prescription n r → ℝ) :
    ∑ w ∈ paths n r k, g (spec w.1 w.2) =
      (2*k:ℕ) * ∑ a ∈ patterns n r k, g a := by
  calc
    _ = ∑ x ∈ (paths n r k).image root, g x.1 := by rw [sum_image root_inj]; rfl
    _ = _ := by
      rw [root_image hr,roots,sum_sigma,mul_sum]
      refine sum_congr rfl fun a ha => ?_
      change (∑ _ ∈ keys a, g a) = _
      rw [sum_const,nsmul_eq_mul,key_card ha]

end Virial.RandomMatching.Inverse.Noise
end

/-! Comparison on all prescriptions, including those with zero probability. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Stein Forcing
variable {n r d k : ℕ} {u v : Stub n r → Fin d} {P : Law (Pairing n r)}
  {s : EdgeSet n r} {A w : ℝ}

theorem realize_typed {I : Type} [Fintype I] (h : (types u v).Nonempty)
    (a b : I → Stub n r) (ha : Function.Injective a) (hb : Function.Injective b)
    (hc : ∀ i, u (a i) = v (b i)) :
    ∃ p : Pairing n r, (∀ x, v (p x) = u x) ∧ ∀ i, p (a i) = b i := by
  suffices ht : ∀ s : Finset I, ∃ p : Pairing n r,
      (∀ x, v (p x) = u x) ∧ ∀ i ∈ s, p (a i) = b i by
    simpa using ht univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨p,ht⟩ := h
    have hp := typed.mp ht
    exact ⟨p,hp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨p,hp,hf⟩ := ih
    let τ := Equiv.swap (p (a i)) (b i)
    have ht : v (p (a i)) = v (b i) := (hp _).trans (hc i)
    have hv (y) : v (τ y) = v y := by
      by_cases h₁ : y = p (a i)
      · rw [h₁,Equiv.swap_apply_left,ht]
      by_cases h₂ : y = b i
      · rw [h₂,Equiv.swap_apply_right,ht]
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    refine ⟨p.trans τ,fun x => (hv _).trans (hp x),?_⟩
    intro j hj
    rcases mem_insert.mp hj with h|h
    · subst j; exact Equiv.swap_apply_left ..
    have hj' : j ≠ i := fun he => hi (he ▸ h)
    change τ (p (a j)) = b j
    rw [Equiv.swap_apply_of_ne_of_ne (fun e => hj' (ha (p.injective e)))
      (fun e => hj' (hb ((hf _ h).symm.trans e))),hf _ h]

theorem product_bound (hA : 0 ≤ A) (hn : 0 < n)
    (hw : ∀ p, P.mass p = if ∀ x, v (p x) = u x then w else 0)
    (hv : large v A) (p : Pairing n r)
    (hk : s.card = k) (ha : A*k ≤ (n:ℝ)) (hf : factor n k A ≤ 1) :
    (1 - factor n k A) * Lift.weight P p s ≤ independent u v p s ∧
      independent u v p s ≤ Lift.weight P p s := by
  by_cases hc : ∀ x ∈ s, u x = v (p x)
  · obtain ⟨q,hq⟩ := atom P
    have ht : (types u v).Nonempty := by
      refine ⟨q,typed.mpr ?_⟩
      by_contra h
      rw [hw,if_neg h] at hq
      exact lt_irrefl _ hq
    obtain ⟨z,hz,he⟩ := realize_typed ht (fun i : ↥s => i.val) (fun i => p i.val)
      Subtype.val_injective (p.injective.comp Subtype.val_injective) (fun i => hc _ i.property)
    have h (x) (hx : x ∈ s) : z x = p x := he ⟨x,hx⟩
    have e : Lift.weight P p s = Lift.weight P z s := by
      rw [Lift.weight,Lift.weight,word_eq_of_fits ((word_fits_iff p z s).mpr h)]
    have f : independent u v p s = independent u v z s :=
      prod_congr rfl fun x hx => by rw [h x hx]
    rw [e,f]
    simpa only [hk,factor] using product_weight hA hn hw hv z hz hk.le ha hf
  · push Not at hc
    obtain ⟨x,hx,he⟩ := hc
    have hz : independent u v p s = 0 :=
      prod_eq_zero hx (by simp [edge,he])
    have hh : Lift.weight P p s = 0 := by
      apply sum_eq_zero
      intro q _
      by_cases ht : ∀ a, v (q a) = u a
      · have hn' : ¬ Fits (word p s) q := by
          intro H
          exact he (by rw [← (word_fits_iff _ _ _).mp H x hx,ht x])
        exact mul_eq_zero_of_right _ (if_neg hn')
      · exact mul_eq_zero_of_left ((hw q).trans (if_neg ht)) _
    simp [hz,hh]

open scoped Fin.NatCast
variable [NeZero k]

def costWord (u v : Stub n r → Fin d) (s t : Side n r k) :=
  ∏ i, edge u v (enter (s i)) (enter (t i)) *
    edge u v (leave (s (i+1))) (leave (t i))

theorem costWord_eq {s t : Side n r k} (hs : fresh s) (ht : fresh t) :
    costWord u v s t = independent u v (realize s t) (slots s) := by
  rw [independent,slots,prod_image (ends_inj hs).injOn,Fintype.prod_sum_type,
    costWord,prod_mul_distrib]
  have h := realized hs ht
  congr 1
  · refine prod_congr rfl fun i _ => ?_
    simp only [ends,Sum.elim_inl,Function.comp_apply,(h i).1]
  · rw [← Equiv.prod_comp (Equiv.addRight (1 : Fin k)) (fun j =>
      edge u v (ends s (Sum.inr j)) (realize s t (ends s (Sum.inr j))))]
    refine prod_congr rfl fun i _ => ?_
    change _ = edge u v (leave (s (i+1))) (realize s t (leave (s (i+1))))
    rw [(h i).2]

end Virial.RandomMatching.Inverse.Noise
end

/-! Removing the distinct-vertex restriction costs a quadratic collision factor. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open scoped Fin.NatCast
variable {n r d k : ℕ} {A : ℝ} {v : Stub n r → Fin d}

private theorem desc_lower {d k : ℕ} (hd : 0 < d) (hk : k ≤ d) {z : ℝ}
    (hz : (k:ℝ)^2/d ≤ z) : (1-z) * (d:ℝ)^k ≤ d.descFactorial k := by
  have hp : 0 < (d:ℝ) := by positivity
  have hu : (k:ℝ)/d ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hk)
  have hb := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -((k:ℝ)/d)) k
  calc
    _ ≤ (1 - (k:ℝ)^2/d) * (d:ℝ)^k :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left hz 1) (by positivity)
    _ = (1 + (k:ℝ)*(-((k:ℝ)/d))) * (d:ℝ)^k := by ring
    _ ≤ (1 + -((k:ℝ)/d))^k * (d:ℝ)^k := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = ((d:ℝ)-k)^k := by
      rw [← mul_pow, add_mul,one_mul,neg_mul,div_mul_cancel₀ _ hp.ne',sub_eq_add_neg]
    _ ≤ _ := by
      rw [← Nat.cast_sub hk]
      exact_mod_cast le_trans (Nat.pow_le_pow_left (show d-k ≤ d+1-k by omega) k)
        (Nat.pow_sub_le_descFactorial d k)

def turns (r : ℕ) : ℝ := (r * (r-1) : ℕ)

theorem missing_card (hn : 0 < n) (hk : k ≤ n) :
    let W := (univ : Finset (Side n r k × Side n r k)) \ paths n r k
    (W.card : ℝ) ≤ 2 * ((k:ℝ)^2/n) * ((n:ℝ) * turns r)^(2*k) := by
  intro W
  have hv : (univ : Finset (Side n r k × Side n r k)).card = (n*(r*(r-1)))^k * (n*(r*(r-1)))^k := by
    simp only [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Turn,Side,slots_total]
  have hh := card_le_card (subset_univ (paths n r k))
  have hd := desc_lower hn hk le_rfl
  have hl : (n.descFactorial k:ℝ) ≤ (n:ℝ)^k := by exact_mod_cast Nat.descFactorial_le_pow n k
  have hm := mul_le_mul_of_nonneg_left (show (n:ℝ)^k - n.descFactorial k ≤
      (k:ℝ)^2/n * (n:ℝ)^k by linarith) (show 0 ≤ (n:ℝ)^k + n.descFactorial k by positivity)
  have hq : ((n:ℝ)^k)^2 - (n.descFactorial k:ℝ)^2 ≤ 2*((k:ℝ)^2/n)*((n:ℝ)^k)^2 := by
    linarith [mul_le_mul_of_nonneg_right hl
      (show 0 ≤ (k:ℝ)^2/n * (n:ℝ)^k by positivity)]
  unfold W
  rw [card_sdiff_of_subset (subset_univ _),Nat.cast_sub hh,hv,paths,card_product,available_card]
  simp only [Nat.cast_mul,Nat.cast_pow]
  rw [← Nat.cast_mul (α := ℝ) r (r-1)]
  change ((n:ℝ)*turns r)^k * ((n:ℝ)*turns r)^k -
    ((n.descFactorial k:ℝ)*turns r^k)*((n.descFactorial k:ℝ)*turns r^k) ≤ _
  rw [mul_comm 2 k,pow_mul,mul_pow]
  linarith [mul_le_mul_of_nonneg_right hq (sq_nonneg ((turns r)^k))]

variable [NeZero k]
def full (u v : Stub n r → Fin d) (k : ℕ) [NeZero k] :=
  ∑ s : Side n r k, ∑ t : Side n r k, costWord u v s t

def distinctSum (u v : Stub n r → Fin d) (k : ℕ) [NeZero k] :=
  ∑ w ∈ paths n r k, costWord u v w.1 w.2

theorem remove_repeats (u : Stub n r → Fin d) (hv : large v A) (hA : 0 ≤ A)
    (hn : 0 < n) (hk : k ≤ n) :
    0 ≤ full u v k - distinctSum u v k ∧
      full u v k - distinctSum u v k ≤ 2*((k:ℝ)^2/n)*(turns r*A)^(2*k) := by
  let g := fun w : Side n r k × Side n r k => costWord u v w.1 w.2
  let W := (univ : Finset (Side n r k × Side n r k)) \ paths n r k
  have he : full u v k - distinctSum u v k = ∑ w ∈ W, g w := by
    rw [show full u v k = ∑ w, g w by rw [Fintype.sum_prod_type]; rfl]
    exact sub_eq_iff_eq_add.mpr (sum_sdiff (subset_univ (paths n r k))).symm
  rw [he]
  have ht := edge_small u hv hA hn
  constructor
  · refine sum_nonneg fun w _ => prod_nonneg fun i _ => ?_
    exact mul_nonneg (ht _ _).1 (ht _ _).1
  calc
    _ ≤ ∑ _w ∈ W, (A/n)^(2*k) := by
      refine sum_le_sum fun w _ => ?_
      have eq : (A/n)^(2*k) = ∏ _i : Fin k, (A/n)*(A/n) := by
        rw [prod_const,card_univ,Fintype.card_fin,pow_mul,sq]
      rw [eq]
      refine prod_le_prod (fun _ _ => mul_nonneg (ht _ _).1 (ht _ _).1) ?_
      intro i _
      exact mul_le_mul (ht _ _).2 (ht _ _).2 (ht _ _).1 (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (missing_card (r := r) hn hk) (by positivity)).trans_eq ?_
      rw [mul_assoc (2*_ : ℝ),← mul_pow,show (n:ℝ)*turns r*(A/n) = turns r*A by field_simp]

end Virial.RandomMatching.Inverse.Noise
end

/-! The unrestricted cycle sum is a trace of two finite matrices of
successive types at a vertex. Dangling labels give zero rows. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Matrix
open scoped Fin.NatCast
variable {n r d k : ℕ} [NeZero k] {u v : Stub n r → Fin d}

def source (u : Stub n r → Fin d) (a : Turn n r → Stub n r) :
    Matrix (Turn n r) (Fin d) ℝ :=
  Matrix.of fun x i => if u (a x) = i then 1 else 0

def dest (u : Stub n r → Fin d) (a : Turn n r → Stub n r) :
    Matrix (Fin d) (Turn n r) ℝ :=
  Matrix.of fun i x => if i = u (a x) then (pop u i)⁻¹ else 0

def table (u : Stub n r → Fin d) := dest u enter * source u leave

theorem turn_step (a : Turn n r → Stub n r) (s t : Turn n r) :
    (source u a * dest v a) s t = edge u v (a s) (a t) := by
  simp only [Matrix.mul_apply,source,dest,Matrix.of_apply,ite_mul,one_mul,zero_mul,
    sum_ite_eq,mem_univ,if_true]
  by_cases h : u (a s) = v (a t)
  · simp [edge,h]
  · simp [edge,h]

def reverse (t : Turn n r) : Turn n r :=
  ⟨t.1,(t.2.val.2,t.2.val.1),Ne.symm t.2.property⟩

def flipping (n r : ℕ) : Equiv.Perm (Turn n r) :=
  ⟨reverse,reverse,fun _ => rfl,fun _ => rfl⟩

theorem turn_reverse (u : Stub n r → Fin d) :
    dest u leave * source u enter = table u := by
  ext i j
  unfold table
  rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp (flipping n r)]
  rfl

theorem turn_return (ha : ∀ i, pop u i = pop v i) (s t : Turn n r) :
    (source v leave * dest u leave) t s = edge u v (leave s) (leave t) := by
  rw [turn_step,edge,edge]
  by_cases h : u (leave s) = v (leave t)
  · rw [if_pos h,if_pos h.symm,ha,h]
  · rw [if_neg h,if_neg (Ne.symm h)]

theorem trace_move {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (A : Matrix X Y ℝ) (B : Matrix Y X ℝ) :
    ((A*B)^k).trace = ((B*A)^k).trace := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  have h (i : ℕ) : (A*B)^i * A = A * (B*A)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',pow_succ',Matrix.mul_assoc,ih]
      simp only [Matrix.mul_assoc]
  rw [hj,pow_succ,← Matrix.mul_assoc,h,Matrix.trace_mul_comm,pow_succ',← Matrix.mul_assoc]

theorem trace_full (ha : ∀ i, pop u i = pop v i) :
    ((table v * table u)^k).trace = full u v k := by
  let A := source u enter
  let B := dest v enter
  let C := source v leave
  let D := dest u leave
  have h : ((table v * table u)^k).trace = (((A*B)*(C*D))^k).trace := by
    have he : D*A = table u := turn_reverse u
    change (((B*C)*table u)^k).trace = _
    rw [← he, ← Matrix.mul_assoc, ← trace_move A ((B*C)*D)]
    simp only [Matrix.mul_assoc]
  rw [h,trace_words,full]
  refine sum_congr rfl fun s _ => ?_
  have hm (i j) : (A*B*(C*D)) i j = ∑ z, (A*B) i z * (C*D) z j := Matrix.mul_apply
  simp only [hm]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun t _ => prod_congr rfl fun i _ => ?_
  exact congrArg₂ (· * ·) (turn_step enter (s i) (t i)) (turn_return ha (s (i+1)) (t i))

end Virial.RandomMatching.Inverse.Noise
end

/-! Conditional mean approximation for arbitrary large classes. The two
step matrix includes all turns and permits collisions. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Stein Forcing
open scoped Fin.NatCast
variable {n r m k d : ℕ} [NeZero k] {P : Law (Pairing n r)}
    {u v : Stub n r → Fin d} {A U w : ℝ}

def expected (P : Law (Pairing n r)) (k : ℕ) :=
  ∑ a ∈ patterns n r k, prob P a

theorem compare_fresh (hr : 3 ≤ r) (hA : 0 ≤ A) (hn : 0 < n)
    (hw : ∀ p, P.mass p = if ∀ x, v (p x) = u x then w else 0)
    (hv : large v A) (ha : A*(2*k:ℕ) ≤ (n:ℝ)) (hf : factor n (2*k) A ≤ 1) :
    (1-factor n (2*k) A)*((2*k:ℕ)*expected P k) ≤ distinctSum u v k ∧
      distinctSum u v k ≤ (2*k:ℕ)*expected P k := by
  rw [expected,← rooted_sum hr,distinctSum,mul_sum]
  have hh (b : Side n r k × Side n r k) (hb : b ∈ paths n r k) :
      (1-factor n (2*k) A) * prob P (spec b.1 b.2) ≤ costWord u v b.1 b.2 ∧
        costWord u v b.1 b.2 ≤ prob P (spec b.1 b.2) := by
    obtain ⟨hs,ht⟩ := mem_paths.mp hb
    rw [costWord_eq hs ht]
    exact product_bound hA hn hw hv _ (slots_card hs) ha hf
  exact ⟨sum_le_sum fun b hb => (hh b hb).1,sum_le_sum fun b hb => (hh b hb).2⟩

theorem turn_bound (r : ℕ) (hA : 0 ≤ A) : turns r * A ≤ base r A := by
  have hr : (r:ℝ) ≤ 2^r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
  have ht : turns r ≤ 2^r * 2^r := by
    rw [turns,Nat.cast_mul]
    exact mul_le_mul hr ((Nat.cast_le.mpr (Nat.sub_le r 1)).trans hr)
      (Nat.cast_nonneg _) (by positivity)
  unfold base
  linarith [mul_le_mul_of_nonneg_right ht hA,show 0 ≤ (2:ℝ)^r*2^r*A by positivity]

theorem mean_trace (b : Budget n r m A U) (hr : 3 ≤ r) (hA : 0 ≤ A)
    (hw : ∀ p, P.mass p = if ∀ x, v (p x) = u x then w else 0)
    (hv : large v A) (hp : ∀ i, pop u i = pop v i) (i : Fin m) :
    |((table v * table u)^(i.val+1)).trace -
      (2*(i.val+1):ℕ) * mean P i| ≤ 2*U^6/n := by
  let j := i.val+1
  have hj : 2*j ≤ 2*m := by unfold j; omega
  have ht : 2*m ≤ 4*m := by omega
  haveI : NeZero j := ⟨by unfold j; omega⟩
  have hb : Blocks P A := ⟨d,u,v,w,hv,hw⟩
  have hm : mean P i = expected P j := rfl
  have h₀ : 0 ≤ mean P i := sum_nonneg fun a _ => Lift.nonneg _ _
  have hm' : mean P i ≤ U^2 :=
    (single_le_sum (f := fun i : Fin m => mean P i)
      (fun _ _ => sum_nonneg fun _ _ => Lift.nonneg _ _) (mem_univ i)).trans (b.first_le hA hb)
  have hn : 0 < (n:ℝ) := by exact_mod_cast b.hn
  have hu := b.pos
  have hz : 0 ≤ factor n (2*j) A := by unfold factor; positivity
  have hF : factor n (2*j) A ≤ factor n (2*m) A := by
    unfold factor
    gcongr
  have hf := compare_fresh hr hA b.hn hw hv (b.type_order hA (hj.trans ht))
    (hF.trans ((b.factor_small hA).trans (by norm_num)))
  have hg := remove_repeats u hv hA b.hn (show j ≤ n by have := b.order_le; omega)
  rw [← hm] at hf
  change |((table v*table u)^j).trace - (2*j:ℕ)*mean P i| ≤ _
  rw [trace_full hp,abs_le]
  have h₁ := b.size_le (2*j) (hj.trans ht)
  have hf' : factor n (2*j) A * ((2*j:ℕ) * mean P i) ≤ 2*U^6/n := by
    rw [le_div_iff₀ hn,mul_right_comm]
    refine (mul_le_mul ((mul_le_mul_of_nonneg_right hF hn.le).trans (b.factor_le hA))
      (mul_le_mul h₁ hm' h₀ hu.le) (by positivity) (by positivity)).trans ?_
    linarith [show 0 ≤ U^6 by positivity]
  have h₂ : 2*((j:ℝ)^2/n)*(turns r*A)^(2*j) ≤ 2*U^6/n := by
    have ha : 0 ≤ turns r*A := mul_nonneg (Nat.cast_nonneg _) hA
    have he := (pow_le_pow_left₀ ha (turn_bound r hA) (2*j)).trans
      ((pow_le_pow_right₀ (one_base r hA) (hj.trans ht)).trans b.grow)
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hn.le
    have h₃ := b.size_le j (by omega)
    refine le_trans (b := 2*U^2*U) ?_ ?_
    · gcongr
    · linarith [pow_le_pow_right₀ b.one (by decide : 3 ≤ 6)]
  constructor <;> linarith [hf.1,hf.2,hg.1,hg.2]

end Virial.RandomMatching.Inverse.Noise
end
