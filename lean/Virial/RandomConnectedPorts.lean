import Virial.RandomConnectedPrices
import Virial.RandomNoiseSizes
import Virial.RandomConnectedClamp

/-!
# Cubic ports, mate sampling on either side and the first return hazard
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

variable {n d : ℕ}
abbrev Port (n : ℕ) := Bool × Stub n 3

def pivot (i : Fin 3) (b : Bool) := if b then i+1 else i+2

def turn (z : Port n) (b : Bool) : Port n := (z.1,z.2.1,pivot z.2.2 b)

theorem turn_inj (b : Bool) : Function.Injective (fun z : Port n => turn z b) := by
  have hh : ∀ (b : Bool) (i j : Fin 3), pivot i b = pivot j b → i = j := by decide
  rintro ⟨r,x,i⟩ ⟨s,y,j⟩ h
  simp only [turn,Prod.mk.injEq] at h ⊢
  exact ⟨h.1,h.2.1,hh _ _ _ h.2.2⟩

theorem exits (z : Port n) (b : Bool) :
    turn z b ≠ z ∧ turn z (!b) ≠ turn z b := by
  have hh : ∀ (i : Fin 3) (b : Bool), pivot i b ≠ i ∧ pivot i (!b) ≠ pivot i b := by decide
  exact ⟨fun h => (hh z.2.2 b).1 (congrArg (fun x : Port n => x.2.2) h),
    fun h => (hh z.2.2 b).2 (congrArg (fun x : Port n => x.2.2) h)⟩

def mate (p : Pairing n 3) (x : Port n) : Port n :=
  if x.1 then (false,p.symm x.2) else (true,p x.2)

theorem mate_twice (p : Pairing n 3) (x : Port n) : mate p (mate p x) = x := by
  rcases x with ⟨_|_,z⟩ <;> simp [mate]

structure Mask (n d : ℕ) where
  left : Stub n 3 → Fin d
  right : Stub n 3 → Fin d
  sample : Pairing n 3
  typed : ∀ x, right (sample x) = left x

variable (B : Mask n d)

def shade (z : Port n) := if z.1 then B.right z.2 else B.left z.2

def pool (x : Port n) := univ.filter (fun z : Port n => z.1 ≠ x.1 ∧ shade B z = shade B x)

theorem pool_mem (x : Port n) : mate B.sample x ∈ pool B x := by
  rcases x with ⟨_|_,z⟩
  · simp [pool,mate,shade,B.typed]
  · simp [pool,mate,shade,← B.typed]

def draw (x : Port n) := Noise.uniform (pool B x) ⟨_,pool_mem B x⟩

theorem pool_left (x : Stub n 3) :
    ((pool B (false,x)).card : ℝ) = Noise.pop B.right (B.left x) := by
  have he : pool B (false,x) =
      (univ.filter (fun z => B.right z = B.left x)).image (Prod.mk true) := by
    ext ⟨b,z⟩
    cases b <;> simp [pool,shade]
  rw [he,card_image_of_injective _ (by intro a b h; exact congrArg Prod.snd h)]
  rfl

theorem pool_right (x : Stub n 3) :
    ((pool B (true,x)).card : ℝ) = Noise.pop B.right (B.right x) := by
  have he : pool B (true,x) =
      (univ.filter (fun z => B.left z = B.right x)).image (Prod.mk false) := by
    ext ⟨b,z⟩
    cases b <;> simp [pool,shade]
  rw [he,card_image_of_injective _ (by intro a b h; exact congrArg Prod.snd h)]
  exact Noise.pop_balance B.typed _

theorem price_lr (x y : Stub n 3) :
    (draw B (false,x)).mass (true,y) = Noise.edge B.left B.right x y := by
  change (if (true,y) ∈ pool B (false,x) then ((pool B (false,x)).card:ℝ)⁻¹ else 0) = _
  rw [pool_left]
  by_cases h : B.left x = B.right y
  · simp [Noise.edge,pool,shade,h]
  · simp [Noise.edge,pool,shade,h,Ne.symm h]

theorem price_rl (x y : Stub n 3) :
    (draw B (true,y)).mass (false,x) = Noise.edge B.left B.right x y := by
  change (if (false,x) ∈ pool B (true,y) then ((pool B (true,y)).card:ℝ)⁻¹ else 0) = _
  rw [pool_right]
  simp [Noise.edge,pool,shade]

theorem draw_small {A : ℝ} (hA : 0 ≤ A) (hn : 0 < n) (hv : Noise.large B.right A)
    (x z : Port n) : (draw B x).mass z ≤ A/n := by
  rcases x with ⟨_|_,x⟩ <;> rcases z with ⟨_|_,z⟩
  · simp [draw,Noise.uniform,pool] <;> positivity
  · rw [price_lr]; exact (Noise.edge_small _ hv hA hn _ _).2
  · rw [price_rl]; exact (Noise.edge_small _ hv hA hn _ _).2
  · simp [draw,Noise.uniform,pool] <;> positivity

theorem port_rare {H : ℝ} (hH : 0 ≤ H) (h : ∀ x z, (draw B x).mass z ≤ H)
    (A : Finset (Port n)) : Rare turn (draw B) A (A.card * H) := by
  intro x b
  let s := univ.filter fun z : Port n => turn z b ∈ A
  have hc : s.card ≤ A.card :=
    card_le_card_of_injOn (fun z => turn z b) (fun z hz => (mem_filter.mp hz).2)
      (turn_inj b).injOn
  simp only [expectation,flag,mul_ite,mul_zero,mul_one,← sum_filter]
  refine (sum_le_sum (s := s) (fun z _ => h x z)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hH

end Route
end Virial.RandomMatching.Connected
