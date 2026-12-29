import Virial.RandomBicyclePorts

/-! A tilted generating sum charges a return to a seen vertex and each
new pending port separately. Its one-step budget retains the base eight. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Explore

variable {n k N : ℕ}

structure Kernel (n N : ℕ) where
  W : Port n → Port n → ℝ
  pos : ∀ x y, 0 ≤ W x y
  small : ∀ x y, W x y ≤ (N:ℝ)⁻¹
  symm : ∀ x y, W x y = W y x
  row : ∀ x, ∑ y, W x y = 1

def bend (k : ℕ) : ℝ := 512 * ((k:ℝ)+1)
def reward (k N : ℕ) : ℝ := N / (((k:ℝ)+1)^2 * bend k ^ 2)
def pace (k m : ℕ) : ℝ := ((k:ℝ)+1+m) * 8^m

theorem bend_one (k : ℕ) : 1 ≤ bend k := by unfold bend; linarith [Nat.cast_nonneg (α := ℝ) k]
theorem bend_pos (k : ℕ) : 0 < bend k := lt_of_lt_of_le zero_lt_one (bend_one k)
theorem pace_pos (k m : ℕ) : 0 < pace k m := by unfold pace; positivity

def charge (k N : ℕ) (a : ℕ) (D : Finset (Vertex n)) (y : Port n) :=
  if y.1 ∈ D then reward k N * bend k ^ 2 else (if a = 1 then 1 else (bend k)⁻¹)

def product (K : Kernel n N) (p : Pairing n 9) (s : EdgeSet n 9) :=
  ∏ i ∈ s, K.W (L i) (R (p i))

def bill (K : Kernel n N) (k : ℕ) (a : Datum n) (Z : EdgeSet n 9)
    (D : Finset (Vertex n)) (A : Finset (Port n)) :=
  product K a.2 (a.1 \ Z) * reward k N ^ ((a.1 \ Z).card + D.card) /
      reward k N ^ (vertices a.2 a.1).card * bend k ^ A.card

theorem product_pos (K : Kernel n N) (p : Pairing n 9) (s : EdgeSet n 9) :
    0 ≤ product K p s := prod_nonneg fun _ _ => K.pos _ _

theorem bill_pos (K : Kernel n N) (k : ℕ) (a : Datum n) (Z : EdgeSet n 9)
    (D : Finset (Vertex n)) (A : Finset (Port n)) : 0 ≤ bill K k a Z D A := by
  have h := product_pos K a.2 (a.1 \ Z)
  have hb := bend_pos k
  unfold bill reward
  positivity

theorem extract (K : Kernel n N) {p : Pairing n 9} {s : EdgeSet n 9}
    {x : Port n} (hx : lead p x ∈ s) :
    product K p s = K.W x (peer p x) * product K p (s.erase (lead p x)) := by
  have he : K.W x (peer p x) = K.W (L (lead p x)) (R (p (lead p x))) := by
    rcases x with ⟨i|i,j⟩
    · rfl
    · simp only [lead,peer,p.apply_symm_apply]
      exact K.symm _ _
  rw [he]
  exact (mul_prod_erase _ _ hx).symm

end Virial.RandomMatching.Bicycle.Explore
