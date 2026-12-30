import Virial.RandomConnectedRecurrence
import Virial.RandomConnectedLayouts

/-!
# An exact variational margin for each witness
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def integerCross (G : Layout) (s : Bool) (x : V → ℤ) (i : V) :=
  ∑ j : F, x ((G s).symm (G (!s) (i,j))).1

theorem vector_integer :
    (∑ i, testVector i) = 0 ∧ (∑ i, (testVector i)^2) = 166 := by decide +kernel

theorem image_integer (h : Bool) :
    ∑ i, (integerCross (witness h) true testVector i)^2 = 1436 := by
  cases h <;> decide +kernel

def testReal (i : V) := (testVector i : ℝ)

theorem certificate (h : Bool) :
    (∑ i, testReal i) = 0 ∧ size testReal = 166 ∧
    size (cross (witness h) true testReal) = 1436 := by
  obtain ⟨ha,hb⟩ := vector_integer
  have hc := image_integer h
  have ht (i : V) : cross (witness h) true testReal i =
      (integerCross (witness h) true testVector i : ℝ) := by
    simp [integerCross,cross,gather,liftRow,testReal]
  unfold size
  simp only [ht,testReal]
  exact ⟨by exact_mod_cast ha,by exact_mod_cast hb,by exact_mod_cast hc⟩

def spectrum (G : Layout) : Set ℝ :=
  {r | ∃ (s : Bool) (x : V → ℝ), (∑ i, x i) = 0 ∧
     r = size (cross G s x) / size x}

def normSq (G : Layout) := sSup (spectrum G)

theorem bounded (G : Layout) : ∀ r ∈ spectrum G, r ≤ 9 := by
  rintro _ ⟨s,x,_,rfl⟩
  rcases (size_nn x).eq_or_lt with he|hp
  · rw [← he,div_zero]; norm_num
  exact (div_le_iff₀ hp).mpr (cross_size G s x)

theorem extremal (G : Layout) : Bound G (normSq G) := by
  intro s x hx
  rcases (size_nn x).eq_or_lt with he|hp
  · have hh := cross_size G s x
    rw [← he,mul_zero] at hh ⊢
    exact hh
  exact (div_le_iff₀ hp).mp (le_csSup (show BddAbove (spectrum G) from ⟨9,bounded G⟩)
    (show size (cross G s x) / size x ∈ spectrum G from ⟨s,x,hx,rfl⟩))

theorem margin (h : Bool) : 121/14 < normSq (witness h) ∧ normSq (witness h) ≤ 9 := by
  obtain ⟨hz,ha,hb⟩ := certificate h
  have hm : 1436/166 ∈ spectrum (witness h) := ⟨true,testReal,hz,by rw [ha,hb]⟩
  exact ⟨lt_of_lt_of_le (by norm_num : (121:ℝ)/14 < 1436/166)
    (le_csSup ⟨9,bounded _⟩ hm),csSup_le ⟨_,hm⟩ (bounded _)⟩

end Window
end Virial.RandomMatching.Connected
