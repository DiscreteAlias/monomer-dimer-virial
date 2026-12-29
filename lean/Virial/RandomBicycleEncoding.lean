import Virial.RandomBicyclePeel
import Virial.RandomBicycleRoutes
import Virial.RandomBicycleExpansion

/-!
# Encoding an actual summand by the same routes at every order

No ordering of stubs or choice of cycle orientations enters this
identity. The ordering chosen for the two or three factors is arbitrary.
-/
noncomputable section
open Finset
open PowerSeries (X)
open scoped Classical
namespace Virial.RandomMatching.Bicycle

variable {n d : ℕ} {p : Pairing n d} {s u a b c : EdgeSet n d}

theorem route_length (hz : Segments p s u a b) (hc : c ∈ inside p s) :
    (cycleRoute hz hc).length a.card b.card = c.card :=
  (length_charge hz hc).symm

theorem second_empty (hz : Segments p s u a b) (hc : c ∈ inside p s) (hb : b = ∅) :
    (cycleRoute hz hc).second = 0 := by
  change bit b c = 0
  simp [hb,bit]

theorem support_size (hz : Segments p s u a b) :
    s.card = (s ∩ u).card + a.card + b.card := by
  have h := card_sdiff_add_card_eq_card (show s ∩ u ⊆ s from inter_subset_left)
  rw [hz.partition,card_union_of_disjoint hz.disjoint] at h
  omega

private theorem last_factor (hz : Segments p s u a b) {x : EdgeSet n d} (hx : x ∈ inside p s)
    {U : Finset (EdgeSet n d)} (hu : U ⊆ inside p s) (hm : U.card ≤ 1) :
    ∃ z : Route, ∃ flag : Bool, (b = ∅ → z.second = 0) ∧
    (∏ c ∈ U, cycleFactor c.card) =
      if flag then cycleFactor (z.length a.card b.card) else 1 := by
  by_cases hn : U.Nonempty
  · have h := card_pos.mpr hn
    obtain ⟨c,hc⟩ := card_eq_one.mp (show U.card = 1 by omega)
    have hc' := hu (show c ∈ U by rw [hc]; simp)
    exact ⟨cycleRoute hz hc',true,second_empty hz hc',by rw [hc,prod_singleton,route_length]; rfl⟩
  · exact ⟨cycleRoute hz hx,false,second_empty hz hx,
      by rw [not_nonempty_iff_eq_empty.mp hn,prod_empty]; rfl⟩

theorem encode (hs : Support p s) (ho : Odd s.card) (hz : Segments p s u a b) :
    ∃ v : Routes, ∃ flag : Bool,
      (b = ∅ → v.x.second = 0 ∧ v.y.second = 0 ∧ v.z.second = 0) ∧
      ∀ t, weight t p s = blockWeight t (s ∩ u).card v flag a.card b.card := by
  have hl := two_cycles hs
  have hu := three_cycles hs ho
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (inside p s).card by omega)
  let T := (inside p s).erase x
  have ht : T.card = (inside p s).card - 1 := card_erase_of_mem hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < T.card by omega)
  have hy' : y ∈ inside p s := (mem_erase.mp hy).2
  have hu' : (T.erase y).card ≤ 1 := by rw [card_erase_of_mem hy]; omega
  obtain ⟨z,flag,hz',hz''⟩ := last_factor hz hx
    (show T.erase y ⊆ inside p s from (erase_subset _ _).trans (erase_subset _ _)) hu'
  refine ⟨⟨cycleRoute hz hx,cycleRoute hz hy',z⟩,flag,
    fun h => ⟨second_empty hz hx h,second_empty hz hy' h,hz' h⟩,?_⟩
  intro t
  have hprod : (∏ c ∈ inside p s, cycleFactor c.card) =
      cycleFactor x.card * (cycleFactor y.card *
        (if flag then cycleFactor (z.length a.card b.card) else 1)) := by
    rw [← hz'',mul_prod_erase T (fun c => cycleFactor c.card) hy]
    exact (mul_prod_erase (inside p s) (fun c => cycleFactor c.card) hx).symm
  simp only [weight,blockWeight,cycleBlock,route_length,support_size hz,hprod]
  congr 1
  ring

theorem critical_encoding (hs : Support p s) (ho : Odd s.card) (hu : Support p u)
    (hc : critical p (s,u)) :
    ∃ a b, Segments p s u a b ∧
      ∃ v : Routes, ∃ flag : Bool,
      (b = ∅ → v.x.second = 0 ∧ v.y.second = 0 ∧ v.z.second = 0) ∧
      ∀ t, weight t p s = blockWeight t (s ∩ u).card v flag a.card b.card := by
  obtain ⟨a,b,hz,_⟩ := critical_segments hs hu hc
  exact ⟨a,b,hz,encode hs ho hz⟩

end Virial.RandomMatching.Bicycle
