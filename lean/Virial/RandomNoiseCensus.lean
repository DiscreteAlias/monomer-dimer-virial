import Virial.RandomNoiseRoot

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

omit [NeZero k] in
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

def root (w : Side n r k × Side n r k) :
    Σ _ : Prescription n r, Stub n r := ⟨spec w.1 w.2,enter (w.1 0)⟩

omit [NeZero k] in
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
