import Virial.RandomRadial
import Virial.RandomRecurrence

/-! The addition formula on equal-cardinality subsets. -/
noncomputable section
open Finset
namespace Virial.RandomMatching
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {n q j : ℕ} {S T B C : Finset α}

theorem covar_walk (f g : ℕ → ℝ) (hS : S.card = n) (hT : T.card = n)
    (hB : B.card = n) (hC : C.card = n) :
    covar S T B C (walk (Fintype.card α) n f) g =
      covar S T B C f (walk (Fintype.card α) n g) := by
  obtain ⟨h, hh⟩ := radial_exists n B C f g
  have hr : ∀ X Y : Finset α, X.card = n → Y.card = n →
      covar X Y C B g f = h (X ∩ Y).card := by
    intro X Y hX hY
    rw [covar_symm, hh Y X hY hX, inter_comm]
  rw [covar_exchanges f g hS hT hB hh, covar_symm S T B C f,
    covar_exchanges g f hT hS hC hr, inter_comm]

theorem realize_inter {t : ℕ} (hN : 2*n ≤ Fintype.card α) (hS : S.card = n)
    (ht : t ≤ n) : ∃ T : Finset α, T.card = n ∧ (S ∩ T).card = t := by
  obtain ⟨U,hU,hu⟩ := exists_subset_card_eq (show t ≤ S.card by omega)
  obtain ⟨V,hV,hv⟩ := exists_subset_card_eq
    (show n-t ≤ Sᶜ.card by rw [card_compl]; omega)
  have h₀ (x : α) (hx : x ∈ V) : x ∉ S := mem_compl.mp (hV hx)
  have hd : Disjoint U V := disjoint_left.mpr fun x hx hy => h₀ x hy (hU hx)
  have he : S ∩ (U ∪ V) = U := by
    ext x
    rw [mem_inter, mem_union]
    exact ⟨fun a => a.2.resolve_right (fun h => h₀ x h a.1), fun a => ⟨hU a,Or.inl a⟩⟩
  exact ⟨U ∪ V, by rw [card_union_of_disjoint hd, hu, hv]; omega, by rw [he,hu]⟩

theorem covar_level_step {i : ℕ} (hi : i+1 ≤ n) (hS : S.card = n) (hT : T.card = n)
    (hB : B.card = n) (hC : C.card = n) {N : ℕ} (hN : Fintype.card α = N)
    {a : ℝ} {g : ℕ → ℝ} (hg : ∀ t, walk N n g t = a * g t) :
    let b (k : ℕ) := covar S T B C (fun u => kernel N n u k) g
    rate N (i+1) * (b i - b (i+1)) = a * b (i+1) := by
  have e := covar_walk (fun u => kernel N n u (i+1)) g hS hT hB hC
  rw [hN] at e
  unfold covar at e
  simp_rw [kernel_step hi, hg] at e
  dsimp only [covar]
  rw [← sum_sub_distrib, mul_sum, mul_sum]
  refine Eq.trans ?_ (e.trans ?_)
  · exact sum_congr rfl (fun _ _ => by ring)
  · exact sum_congr rfl (fun _ _ => by ring)

theorem kernel_total {i : ℕ} (hq : 2 ≤ q) (hi : i ≤ n) (hS : S.card = n)
    (hB : B.card = n) (hN : Fintype.card α = (q+1)*n) :
    ∑ p, kernel ((q+1)*n) n (hit S B p) i = (Fintype.card (Equiv.Perm α):ℝ) := by
  induction i with
  | zero => simp [kernel, scale]
  | succ i ih =>
    have h := covar_level_step hi hS hS hB hB hN (a := 0) (g := fun _ => 1)
      (by intro t; simp [walk])
    simp only [covar, mul_one, zero_mul] at h
    have he := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (rate_pos hq hi).ne')
    exact he.symm.trans (ih (by omega))

end Virial.RandomMatching
