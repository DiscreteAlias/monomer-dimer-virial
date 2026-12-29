import Virial.RandomLiftRealize
import Mathlib.Data.Countable.Basic

/-! A single public rule for every fixed base of the given degree. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Bass Estimation

variable {r : ℕ}

def code (F : Base r) : Σ n : ℕ, Fin n → Fin n → Bool :=
  ⟨F.order,fun i j => decide (F.graph.Adj i j)⟩

theorem code_injective : Function.Injective (code (r := r)) := by
  rintro ⟨n,G,hr,hg,hb⟩ ⟨m,H,hr',hg',hb'⟩ h
  obtain ⟨he,hf⟩ := Sigma.mk.inj h
  change n = m at he
  subst m
  have e : G = H := by
    apply SimpleGraph.ext
    funext i j
    apply propext
    have hw := congrFun (congrFun (eq_of_heq hf) i) j
    have ht := congrArg (fun b : Bool => b = true) hw
    simpa using Iff.of_eq ht
  subst H
  rfl

theorem enumerate [Nonempty (Base r)] :
    ∃ H : ℕ → Base r, Function.Surjective H := by
  haveI : Countable (Base r) := code_injective.countable
  exact exists_surjective_nat _

def rule (hd : 3 ≤ r) (H : ℕ → Base r) (n k : ℕ) (z : ℝ) :=
  estimate (fun i => (H i).characteristic) (fun i => model hd (H i))
    (range (n+1)) n r k (depth n r k) z

theorem universal [Nonempty (Base r)] (hd : 3 ≤ r) :
    ∃ f : ℕ → ℕ → ℝ → Polynomial ℝ, ∀ (F : Base r) (law : (n : ℕ) → Law (Pairing n r))
        (l : Filter ℕ) (order : ℕ → ℕ), l ≤ atTop → Tendsto order l atTop →
        Tendsto (fun n => (order n:ℝ)/n) l (𝓝 0) → (∀ᶠ n in l, IsLift F (law n)) →
        Tendsto (fun n => eventMass (law n)
          {p | f n (order n) (observation p (order n)) ≠ F.characteristic}) l (𝓝 0) := by
  obtain ⟨H,hh⟩ := enumerate (r := r)
  refine ⟨rule hd H,?_⟩
  intro F law l order hl hg hk hp
  obtain ⟨j,rfl⟩ := hh F
  exact random_lift_recovery hd hl H j hg hk hp

end Virial.RandomMatching.Inverse.Lift
