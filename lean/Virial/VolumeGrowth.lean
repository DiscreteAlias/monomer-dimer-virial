import Virial.PeriodQuotient
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Data.Set.Finite.Lattice

/-! Arbitrarily many distinct vertices eventually survive in every
period quotient, independently of the chosen representatives. -/
noncomputable section
namespace Virial
open Filter

variable {X T E : Type} [AddCommGroup T] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph X} [G.LocallyFinite] {p : X → E} {L : T →+ E}
  {apart : X → X → Prop} {sites degree : ℕ} {gap outer : ℝ}

theorem Realization.volume_growth (h : Realization G p apart L degree sites gap outer)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (Q : ∀ j, Volume G p L (k j)) :
    Tendsto (fun j => ((Finset.univ : Finset (Q j).W).card : ℝ)) atTop atTop := by
  letI : Infinite X := ⟨fun hf => h.infinite (Set.finite_range p)⟩
  let f := Infinite.natEmbedding X
  suffices ht : Tendsto (fun j => (Finset.univ : Finset (Q j).W).card) atTop atTop from
    tendsto_natCast_atTop_atTop.comp ht
  refine tendsto_atTop.2 fun n => ?_
  let d : Fin n × Fin n → ℝ := fun u => dist (p (f u.1.val)) (p (f u.2.val))
  obtain ⟨b,hb⟩ := (Set.finite_range d).bddAbove
  obtain ⟨m,hm⟩ := exists_nat_ge b
  filter_upwards [hk.eventually (eventually_ge_atTop (m * 2 + 6))] with j hj
  obtain ⟨φ,_,_,hφ⟩ := h.volume_map (m := m) hj (Q j) (f 0) ((Q j).π (f 0))
  have hi : Function.Injective (fun i : Fin n => φ (f i.val)) := by
    intro u v he
    apply Fin.ext
    apply f.injective
    apply hφ _ _ _ he
    have hd : d (u,v) ≤ b := hb (Set.mem_range_self (u,v))
    exact (hd.trans hm).trans (le_add_of_nonneg_right (by norm_num))
  simpa using Fintype.card_le_of_injective _ hi

end Virial
