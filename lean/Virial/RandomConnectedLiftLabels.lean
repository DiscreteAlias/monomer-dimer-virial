import Virial.RandomConnectedGoodMasks

/-!
# Canonical lift labels and uniform mask estimate for every choice of lift permutations
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window


variable {n N l : ℕ}

def address (e : Fin n ≃ V × Fin N) (G : Layout) (s : Bool) :
    Stub n 3 ≃ E × Fin N where
  toFun x := (G s ((e x.1).1,x.2),(e x.1).2)
  invFun y := (e.symm (((G s).symm y.1).1,y.2),((G s).symm y.1).2)
  left_inv := by intro x; simp
  right_inv := by intro y; simp

def fibreLabel (e : Fin n ≃ V × Fin N) (G : Layout) (s : Bool) (x : Stub n 3) :=
  (address e G s x).1

theorem lift_fibres (e : Fin n ≃ V × Fin N) (G : Layout) (s : Bool) :
    Fibres (fibreLabel e G s) G s := by
  refine ⟨fun i => ?_,fun x => ⟨(e x).1,fun _ => rfl⟩⟩
  have hn : n = 22*N := by simpa [V] using Fintype.card_congr e
  have hc : (univ.filter fun x => fibreLabel e G s x = i).card = (univ : Finset (Fin N)).card := by
    refine card_bij (fun x _ => (address e G s x).2) (fun _ _ => mem_univ _) ?_ ?_
    · intro x hx y hy he
      exact (address e G s).injective (Prod.ext
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he)
    intro z _
    exact ⟨(address e G s).symm (i,z),mem_filter.mpr ⟨mem_univ _,by simp [fibreLabel]⟩,
      by simp⟩
  unfold Noise.pop
  rw [hc,card_univ,Fintype.card_fin,hn]
  push_cast
  ring

def permuteCopies (σ : E → Equiv.Perm (Fin N)) : Equiv.Perm (E × Fin N) where
  toFun y := (y.1,σ y.1 y.2)
  invFun y := (y.1,(σ y.1).symm y.2)
  left_inv := by intro x; simp
  right_inv := by intro y; simp

def lifted (e : Fin n ≃ V × Fin N) (G : Layout) (σ : E → Equiv.Perm (Fin N)) : Pairing n 3 :=
  ((address e G false).trans (permuteCopies σ)).trans (address e G true).symm

theorem lift_type (e : Fin n ≃ V × Fin N) (G : Layout) (σ : E → Equiv.Perm (Fin N)) :
    ∀ i, fibreLabel e G true (lifted e G σ i) = fibreLabel e G false i := by
  intro i
  simp only [fibreLabel,lifted,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem lift_mixing (e : Fin n ≃ V × Fin N) (h : Bool) (σ : E → Equiv.Perm (Fin N))
    (hn : 4 ≤ n) (hc : growth^l ≤ n) (ha : ampl l ≤ (25/18)^l) :
    eventMass (Noise.marks n 3 positive)
      {D | ¬mixes h (lift_type e (witness h) σ) D l} ≤ risk l :=
  masks_mix (lift_fibres ..) (lift_fibres ..) (lift_type e (witness h) σ) hn hc ha

end Window
end Virial.RandomMatching.Connected
