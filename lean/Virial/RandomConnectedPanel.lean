import Virial.RandomConnectedSamplePath
import Virial.RandomConnectedRecordCost

/-!
# Recover a regular centered square from a deterministic list of single-path readings
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

open Search
variable {n k m : ℕ} {p w : Pairing n 3} {s U : EdgeSet n 3} {P : Law (Pairing n 3)}
  {A : ℝ} {i j : Fin m}

variable {l : ℕ} {B : Mask n 67} {h : Bool} {δ c w₀ C : ℝ}

structure Piece (B : Mask n 67) (F : Prescription n 3) (l k : ℕ) where
  blocked : Rows n
  x : Port n
  y : Port n
  a : ℕ
  b : ℕ
  room : Room B F blocked x y
  sides : side x.1 a ≠ side y.1 b
  left : 2*a ≤ l
  right : 2*b ≤ l
  width : (Residual.sources F).card + 2*(a+b+1) ≤ k

variable {F : Prescription n 3}

def Piece.cost (z : Piece B F l k) :=
  2^(z.a+z.b)/(n:ℝ)*rateConstant z.a z.b k 67 200 (rowCost z.blocked z.a z.b 200) 3000 1

def Piece.net (z : Piece B F l k) (p : Pairing n 3) :=
  (Route.count F z.blocked z.x z.y z.a z.b p:ℝ) - Route.center n z.a z.b

theorem piece_bound (hg : Accurate B h δ) (hd : δ+l*(67*(δ*42)) ≤ decay^l)
    (hn : 0 < n) (hc : growth^l ≤ n)
    (hw : ∀ p, P.mass p = if ∀ i, B.right (p i) = B.left i then w₀ else 0)
    (hl : Noise.large B.right 200)
    (hz : (200:ℝ)*k ≤ (n:ℝ)) (hf : k*((200:ℝ)/n*k) ≤ (1:ℝ)/2)
    (hq : 0 < prob P F) (z : Piece B F l k) :
    refreshed P F (fun p => (z.net p)^2) ≤ z.cost := by
  have ht := growth_bounds.2.2.1
  have ha := z.left
  have hb := z.right
  exact witness_path hg hd hn hw hl z.width hz hf hq (half_depth hc ha)
    (half_depth hc hb) z.room z.sides (by omega) (by omega)
    ((pow_le_pow_right₀ (by linarith : 1 ≤ growth) (by omega : z.a+z.b ≤ l)).trans hc)

def splitCost (U : EdgeSet n 3) (j : Fin m) (p : Pairing n 3) :=
  touching U j p - ((several U (lengthOf j) 2 p).card:ℝ)

/-- Only a pointwise identity of finite counts and a deterministic scalar budget. -/
def Single (B : Mask n 67) (F : Prescription n 3) (U : EdgeSet n 3)
    (l k : ℕ) (j : Fin m) (c C : ℝ) :=
  ∃ (r : ℕ) (z : Fin r → Piece B F l k),
    (∀ p, Fits F p → splitCost U j p - c = ∑ i, (z i).net p) ∧
    (r:ℝ) * (∑ i, (z i).cost) ≤ C*cycleScale n j

theorem single_bound (hg : Accurate B h δ) (hd : δ+l*(67*(δ*42)) ≤ decay^l)
    (hn : 0 < n) (hc : growth^l ≤ n)
    (hw : ∀ p, P.mass p = if ∀ i, B.right (p i) = B.left i then w₀ else 0)
    (hl : Noise.large B.right 200)
    (hz : (200:ℝ)*k ≤ (n:ℝ)) (hf : k*((200:ℝ)/n*k) ≤ (1:ℝ)/2)
    (hq : 0 < prob P F) (hs : Single B F U l k j c C) :
    refreshed P F (fun p => (splitCost U j p - c)^2) ≤ C*cycleScale n j := by
  obtain ⟨r,z,he,ht⟩ := hs
  obtain ⟨p,_,hp⟩ := witness_of_prob hq
  have hm := moment_sum P (fun i q => (z i).net (force F q))
  rw [Fintype.card_fin] at hm
  unfold refreshed
  simp_rw [he _ (force_fits _ (consistent_of_fits hp) _)]
  exact hm.trans ((mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    piece_bound hg hd hn hc hw hl hz hf hq (z i)) (Nat.cast_nonneg r)).trans ht)

end Window
end Virial.RandomMatching.Connected
