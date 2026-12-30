import Virial.RandomConnectedPhysical

/-!
# Replacement products on an ordered physical path

A previously matched edge contributes exactly one, even if traversed
backwards. Every remaining source contributes exactly one class factor.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

variable {n d : ℕ} {x y : Port n} {a b : Arm n} {e : Step n}
    {p : Pairing n 3} {F : Prescription n 3}

def charge (D : Port n → Law (Port n)) (e : Step n) :=
  (D e.1).mass e.2

def fee (D : Port n → Law (Port n)) (x y : Port n) (a b : Arm n) :=
  wt turn D x a * wt turn D y b *
    (D (finish turn x a)).mass (finish turn y b)

theorem edge_product (D : Port n → Law (Port n)) (x : Port n) (a : Arm n) :
    ((edges x a).map (charge D)).prod = (2:ℝ)^a.length * wt turn D x a := by
  induction a generalizing x with
  | nil => simp [edges,wt]
  | cons i a ih =>
    obtain ⟨z,c⟩ := i
    rw [edges,List.map_cons,List.prod_cons,ih,List.length_cons,pow_succ,wt]
    unfold charge
    dsimp only
    ring

theorem all_charges (D : Port n → Law (Port n)) (x y : Port n) (a b : Arm n) :
    ((bridge x y a b).map (charge D)).prod = (2:ℝ)^(a.length+b.length) * fee D x y a b := by
  simp only [bridge,List.map_append,List.prod_append,edge_product,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,fee,pow_add]
  unfold charge
  dsimp only
  ring

def held (B : Mask n d) (p : Pairing n 3) (S : EdgeSet n 3) :=
  clamp (draw B) (pins p S) (mate p)

theorem charge_free (B : Mask n d) (he : across e) :
    charge (draw B) e = Noise.edge B.left B.right (orient e).1 (orient e).2 := by
  rcases e with ⟨⟨_|_,x⟩,⟨_|_,y⟩⟩ <;> simp [charge,orient,across,price_lr,price_rl] at he ⊢

theorem charge_held (B : Mask n d) (S : EdgeSet n 3) (he : across e)
    (hp : p (orient e).1 = (orient e).2) :
    charge (held B p S) e = if (orient e).1 ∈ S then 1 else
      Noise.edge B.left B.right (orient e).1 (p (orient e).1) := by
  rw [hp,← charge_free B he]
  unfold charge held clamp
  by_cases h : (orient e).1 ∈ S
  · rw [if_pos ((source_pin he hp).mpr h),if_pos h,mate_of_fit he hp]
    simp [fixed]
  · rw [if_neg (mt (source_pin he hp).mp h),if_neg h]

theorem charged_sources (B : Mask n d) (S : EdgeSet n 3) (l : Links n)
    (hs : ∀ e ∈ l, across e) (hp : Fits (l.map orient) p)
    (hu : ((l.map orient).map Prod.fst).Nodup) :
    (l.map (charge (held B p S))).prod =
      Noise.independent B.left B.right p (Residual.sources (l.map orient) \ S) := by
  let w := fun i => if i ∈ S then (1:ℝ) else Noise.edge B.left B.right i (p i)
  have he : Noise.independent B.left B.right p (Residual.sources (l.map orient) \ S) =
      ∏ i ∈ Residual.sources (l.map orient), w i := by
    unfold Noise.independent
    rw [show Residual.sources (l.map orient) \ S =
        (Residual.sources (l.map orient)).filter (fun i => i ∉ S) by ext; simp,prod_filter]
    simp [w]
  rw [he]
  clear he
  induction l with
  | nil => simp [Residual.sources]
  | cons e l ih =>
    rw [List.map_cons,List.map_cons,List.nodup_cons] at hu
    rw [List.map_cons,List.prod_cons,charge_held B S (hs e (List.mem_cons_self ..))
      (hp _ (List.mem_map.mpr ⟨e,List.mem_cons_self ..,rfl⟩))]
    have hs' (f) (hf : f ∈ l) := hs f (List.mem_cons_of_mem e hf)
    have hp' : Fits (l.map orient) p := by
      intro z hz
      exact hp _ (by rw [List.map_cons]; exact List.mem_cons_of_mem _ hz)
    rw [ih hs' hp' hu.2]
    have hx : (orient e).1 ∉ Residual.sources (l.map orient) := by
      simpa only [Residual.sources,List.mem_toFinset] using hu.1
    rw [show Residual.sources ((e::l).map orient) =
      insert (orient e).1 (Residual.sources (l.map orient)) by simp [Residual.sources],
      prod_insert hx]
    rfl

end Route
end Virial.RandomMatching.Connected
