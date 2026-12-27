import Virial.SlitDisk
import Virial.RectangleTurns
import Virial.ImagePath

/-! Read both cuts at each closed midpoint. At the northwest corner
take the terminal disk of the top side to certify the imaginary sign. -/
noncomputable section
namespace Virial.Rect
open Grid Grid.Records Set Complex

def Position (j : ℕ) (t : ℝ) (w : ℂ) : Prop :=
  match j with
  | 0 => w ∈ slitPlane
  | 1 => (t ≤ 1/2 → -w ∈ slitPlane) ∧ (1/2 ≤ t → w ∈ slitPlane) ∧
    (t = 0 → 0 < w.im) ∧ (t = 1/2 → w.im < 0)
  | 2 => (t ≤ 1/2 → w ∈ slitPlane) ∧ (1/2 ≤ t → -w ∈ slitPlane) ∧
    (t = 1/2 → 0 < w.im)
  | 3 => -w ∈ slitPlane ∧ (t = 1 → w.im < 0)
  | _ => True

theorem position {j lo hi r : ℕ} {t : ℝ} {v : Point} {w : ℂ}
    (hl : lo ≤ t*mesh) (hh : t*mesh ≤ hi)
    (hd : Hit v r w) (hc : cut j lo hi v r = true) : Position j t w := by
  norm_num [mesh] at hl hh
  have h₁ (h : t ≤ 1/2) : lo ≤ 16384 := by
    exact_mod_cast (show (lo:ℝ) ≤ 16384 by linarith)
  have h₂ (h : 1/2 ≤ t) : 16384 ≤ hi := by
    exact_mod_cast (show (16384:ℝ) ≤ hi by linarith)
  match j with
  | 0 => exact hd.right hc
  | 1 =>
    simp only [cut,decide_eq_true_eq] at hc
    refine ⟨fun h => hd.left (hc.1 (h₁ h)),fun h => hd.right (hc.2.1 (h₂ h)),?_,?_⟩
    · intro ht
      have hz : lo = 0 := by exact_mod_cast (show (lo:ℝ) = 0 by linarith [show (0:ℝ) ≤ lo from Nat.cast_nonneg _])
      exact hd.above (hc.2.2.1 hz)
    exact fun h => hd.below (hc.2.2.2 (h₁ h.le) (h₂ h.ge))
  | 2 =>
    simp only [cut,decide_eq_true_eq] at hc
    exact ⟨fun h => hd.right (hc.1 (h₁ h)), fun h => hd.left (hc.2.1 (h₂ h)),
      fun h => hd.above (hc.2.2 (h₁ h.le) (h₂ h.ge))⟩
  | 3 =>
    simp only [cut,decide_eq_true_eq] at hc
    refine ⟨hd.left hc.1,fun h => hd.below (hc.2 ?_)⟩
    exact_mod_cast (show (32768:ℝ) ≤ hi by linarith)
  | _+4 => trivial

theorem on_boundary {f : ℂ → ℂ}
    (encloses : ∀ a ∈ fourRows, ∀ z, (decode 3 a).domain.has z → (fourImage a).has (f z))
    (j : ℕ) (hj : j < 4) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    Position j t (f (edge j t) - fourTest.target.center) := by
  obtain ⟨a,ha,hs,hl,hh,hz⟩ := covers_interval four_chain (show j < 5 by omega) ht
  have hc := cuts_ok
  rw [← fourImages_ok.ordered] at hc
  have h := checked hc ha (by omega)
  simp only [row,Bool.and_eq_true,decide_eq_true_eq,hs] at h
  exact position hl hh (shifted (encloses a ha _ hz) h.1) h.2

theorem two_turns {f : ℂ → ℂ}
    (encloses : ∀ a ∈ fourRows, ∀ z, (decode 3 a).domain.has z → (fourImage a).has (f z)) :
    TwoTurns (fun z => f z - fourTest.target.center) := by
  have h := on_boundary encloses
  have h0 : (0:ℝ) ≤ 1/2 := by norm_num
  have h1 : (1/2:ℝ) ≤ 1 := by norm_num
  have hs := h 1 (by decide)
  have he := h 2 (by decide)
  simp only [Position] at hs he
  refine ⟨h 0 (by decide),fun t ht => ?_,fun t ht => ?_,fun t ht => ?_,fun t ht => ?_,
    fun t ht => ?_,(hs 0 ⟨le_rfl,zero_le_one⟩).2.2.1 rfl,
    (hs _ ⟨h0,h1⟩).2.2.2 rfl,(he _ ⟨h0,h1⟩).2.2 rfl,?_⟩
  · exact (hs t ⟨ht.1,ht.2.trans h1⟩).1 ht.2
  · exact (hs t ⟨h0.trans ht.1,ht.2⟩).2.1 ht.1
  · exact (he t ⟨ht.1,ht.2.trans h1⟩).1 ht.2
  · exact (he t ⟨h0.trans ht.1,ht.2⟩).2.1 ht.1
  · exact (h 3 (by decide) t ht).1
  rw [← nw]
  exact (h 3 (by decide) 1 ⟨zero_le_one,le_rfl⟩).2 rfl

end Virial.Rect
