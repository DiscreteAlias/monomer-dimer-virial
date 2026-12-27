import Virial.FourRectangle
import Virial.LogChange

/-! Positive orientation starts at the northwest corner. Split the
bottom and right sides at their midpoints to accommodate changes of
logarithm branch. The real increments are unique and add on products. -/
noncomputable section
namespace Virial.Rect
open Set Complex

def Winds (f : ℂ → ℂ) (n : ℕ) : Prop :=
  ∃ a b c d e h : ℝ,
    Change (f ∘ edge 0) 0 1 a ∧
    Change (f ∘ edge 1) 0 (1/2) b ∧ Change (f ∘ edge 1) (1/2) 1 c ∧
    Change (f ∘ edge 2) 0 (1/2) d ∧ Change (f ∘ edge 2) (1/2) 1 e ∧
    Change (f ∘ edge 3) 0 1 h ∧
    a + b + c + d + e + h = n * (2 * Real.pi)

variable {f g : ℂ → ℂ} {m n : ℕ}

theorem Winds.unique (u : Winds f m) (v : Winds f n) : m = n := by
  obtain ⟨a,b,c,d,e,h,A,B,C,D,E,H,hs⟩ := u
  obtain ⟨i,j,k,l,p,q,I',J,K,L,P,Q,ht⟩ := v
  rw [A.unique I' (by norm_num), B.unique J (by norm_num), C.unique K (by norm_num),
    D.unique L (by norm_num), E.unique P (by norm_num), H.unique Q (by norm_num)] at hs
  have he := mul_right_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) (hs.symm.trans ht)
  exact_mod_cast he

theorem Winds.mul (u : Winds f m) (v : Winds g n) :
    Winds (fun z => f z * g z) (m+n) := by
  obtain ⟨a,b,c,d,e,h,A,B,C,D,E,H,hs⟩ := u
  obtain ⟨i,j,k,l,p,q,I',J,K,L,P,Q,ht⟩ := v
  refine ⟨_,_,_,_,_,_, A.mul I', B.mul J, C.mul K, D.mul L, E.mul P, H.mul Q, ?_⟩
  rw [Nat.cast_add, add_mul, ← hs, ← ht]
  ring

theorem change_log {L : ℂ → ℂ} (hc : ContinuousOn L box)
    (he : ∀ z ∈ box, exp (L z) = f z)
    {j : ℕ} (hj : j < 4) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    Change (f ∘ edge j) a b ((L (edge j b)).im - (L (edge j a)).im) := by
  have hm : MapsTo (edge j) (Icc a b) box :=
    fun _ ht => edge_in hj ⟨ha.trans ht.1,ht.2.trans hb⟩
  exact ⟨L ∘ edge j,hc.comp (continuous_edge j).continuousOn hm,fun t ht => he _ (hm ht),rfl⟩

theorem zero_free (hc : ContinuousOn f box) (hz : ∀ z ∈ box, f z ≠ 0) : Winds f 0 := by
  obtain ⟨L,hL,hf⟩ := continuous_log convex_box
    ⟨edge 0 0,edge_in (by decide : 0 < 4) (left_mem_Icc.mpr zero_le_one)⟩ hc hz
  refine ⟨_,_,_,_,_,_,change_log hL hf (by decide) le_rfl le_rfl,
    change_log hL hf (by decide) le_rfl (by norm_num),
    change_log hL hf (by decide) (by norm_num) le_rfl,
    change_log hL hf (by decide) le_rfl (by norm_num),
    change_log hL hf (by decide) (by norm_num) le_rfl,
    change_log hL hf (by decide) le_rfl le_rfl,?_⟩
  rw [nw, sw, se, ne_corner, Nat.cast_zero]
  ring

theorem Winds.pow_one (u : Winds f 1) (k : ℕ) : Winds (fun z => f z ^ k) k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact zero_free continuousOn_const (fun _ _ => one_ne_zero)
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul u

end Virial.Rect
