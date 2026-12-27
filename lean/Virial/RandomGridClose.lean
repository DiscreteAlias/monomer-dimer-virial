import Virial.RandomMomentOps

/-! Simultaneous bounds and first-moment approximation under finite products. -/

noncomputable section
open Finset Filter Topology
namespace Virial.RandomMatching.Grid

variable {r : ℕ} {f g u v : Obs r}

structure Close (f g : Obs r) : Prop where
  left : Bdd f
  right : Bdd g
  tiny : Tiny (fun n p => f n p - g n p)

theorem Close.congr (h : Close f g)
    (hf : ∀ᶠ n in atTop, ∀ p, f n p = u n p)
    (hg : ∀ᶠ n in atTop, ∀ p, g n p = v n p) : Close u v := by
  refine ⟨h.left.congr hf, h.right.congr hg, h.tiny.congr ?_⟩
  filter_upwards [hf, hg] with n hn hm
  exact fun p => congrArg₂ (· - ·) (hn p) (hm p)

theorem close_refl (h : Bdd f) : Close f f := by
  refine ⟨h, h, ?_⟩
  simpa only [sub_self] using (tiny_tendsto (r := r) (u := fun _ => 0) tendsto_const_nhds)

theorem close_const (x : ℝ) : Close (r := r) (fun _ _ => x) (fun _ _ => x) :=
  close_refl (bdd_const x)

theorem close_tendsto {s : ℕ → ℝ} {x : ℝ} (h : Tendsto s atTop (𝓝 x)) :
    Close (r := r) (fun n _ => s n) (fun _ _ => x) := by
  have ht : Tendsto (fun n => s n - x) atTop (𝓝 0) := by
    simpa only [sub_self] using h.sub_const x
  exact ⟨bdd_tendsto h, bdd_const x, tiny_tendsto ht⟩

theorem Close.mul (h : Close f g) (k : Close u v) :
    Close (fun n p => f n p * u n p) (fun n p => g n p * v n p) := by
  refine ⟨h.left.mul k.left, h.right.mul k.right, ?_⟩
  have ht := h.tiny.mul (h.left.sub h.right) k.left
  have hu := k.tiny.mul (k.left.sub k.right) h.right
  exact (ht.add hu).congr (Eventually.of_forall fun n p => by ring)

theorem Close.sub (h : Close f g) (k : Close u v) :
    Close (fun n p => f n p - u n p) (fun n p => g n p - v n p) := by
  refine ⟨h.left.sub k.left, h.right.sub k.right, ?_⟩
  exact (h.tiny.sub k.tiny).congr (Eventually.of_forall fun n p => by ring)

theorem close_sum {ι : Type*} (s : Finset ι) (F G : ι → Obs r)
    (h : ∀ i ∈ s, Close (F i) (G i)) :
    Close (fun n p => ∑ i ∈ s, F i n p) (fun n p => ∑ i ∈ s, G i n p) := by
  refine ⟨bdd_sum s F (fun i hi => (h i hi).left),
    bdd_sum s G (fun i hi => (h i hi).right), ?_⟩
  have ht := tiny_sum s (fun i n p => F i n p - G i n p) (fun i hi => (h i hi).tiny)
  exact ht.congr (Eventually.of_forall fun n p => by rw [sum_sub_distrib])

end Virial.RandomMatching.Grid
