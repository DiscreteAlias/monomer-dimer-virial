import Virial.RandomBicycleRate

/-! Deflating the leading nonconstant root in the two-step path recurrence. -/
noncomputable section
namespace Virial.RandomMatching.Bicycle.Slot

def b := root^2
def c := 9*(9-Real.sqrt 17)/2 - 16
def small := 9*(9+Real.sqrt 17)/2 - 16 - b

theorem b_bounds : 40 ≤ b ∧ b ≤ 64 := by
  unfold b
  constructor <;> nlinarith [root_bounds.1,root_bounds.2]

theorem c_bounds : 5 ≤ c ∧ c ≤ 6 := by
  unfold c
  constructor <;> nlinarith [Real.sqrt_nonneg 17,Real.sq_sqrt (by norm_num : (0:ℝ) < 17).le]

theorem split_roots : b * small = 64 ∧ b + small + c = 49 ∧
    (b + small) * c = 256 := by
  have hz := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
  have he : 9*(9+Real.sqrt 17)/2 = sigma^2 := by
    unfold sigma
    nlinarith
  unfold small b c
  refine ⟨?_,by ring,?_⟩
  · rw [he]
    linear_combination -(root^2+8+sigma*root)*root_equation
  · linear_combination -81/4*hz

theorem small_bounds : 0 ≤ small ∧ small ≤ 2 := by
  have h := split_roots.1
  have hb := b_bounds.1
  constructor <;> nlinarith

abbrev Seq := ℕ → ℝ
def diff (s : Seq) (n : ℕ) := s (n+1) - b*s n
def first (s : Seq) (n : ℕ) := s (n+1) - small*s n
def second (s : Seq) (n : ℕ) := s (n+2)+7*s (n+1)-8*s n
def third (s : Seq) (n : ℕ) :=
  s (n+3)+(8-c)*s (n+2)+(64-8*c)*s (n+1)+512*s n
def fourth (s : Seq) (n : ℕ) :=
  s (n+4)+5*s (n+3)+33*s (n+2)+320*s (n+1)+4096*s n

def stencil (s : Seq) (n : ℕ) :=
  s (n+11)-29*s (n+10)-440*s (n+9)-2109*s (n+8)-37119*s (n+7)-
  449904*s (n+6)-2050944*s (n+5)-8014848*s (n+4)-112128000*s (n+3)-
  347078656*s (n+2)+1543503872*s (n+1)-1073741824*s n

def quad (a : ℝ) (s : Seq) (n : ℕ) := s (n+2) - a*s (n+1) + 64*s n
def mid (s : Seq) (n : ℕ) :=
  s (n+4) - 49*s (n+3) + 384*s (n+2) - 3136*s (n+1) + 4096*s n

theorem split_first (s : Seq) : first (diff s) = quad (b+small) s := by
  funext n
  simp only [first,diff,quad,Nat.add_assoc]
  linear_combination s n * split_roots.1

theorem split_quad (s : Seq) : quad c (quad (b+small) s) = mid s := by
  funext n
  simp only [quad,mid,Nat.add_assoc]
  linear_combination -(s (n+3)+64*s (n+1))*split_roots.2.1 + s (n+2)*split_roots.2.2

theorem factorization (s : Seq) :
    fourth (second (third (first (diff s)))) = stencil s := by
  have h : third (first (diff s)) = fun i => mid s (i+1) + 8 * mid s i := by
    rw [split_first,← split_quad]
    funext n
    simp only [third,quad,Nat.add_assoc]
    ring
  rw [h]
  funext n
  simp only [fourth,second,mid,stencil,Nat.add_assoc]
  ring

end Virial.RandomMatching.Bicycle.Slot
