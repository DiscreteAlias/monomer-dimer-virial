import Virial.RandomConnectedCircuitSite

/-!
# Extending a nonbacktracking chain preserves its two possible boundary sites
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

open Search
variable {n : ℕ} {p : Pairing n 3} {S U : EdgeSet n 3} {x y z : Stub n 3}
  {b : Bool} {r : Site n}

def cutsAt (p : Pairing n 3) (S U : EdgeSet n 3) (r v : Site n) :=
  ∀ c x y, x ∈ U → y ∈ S → y ∉ U → site p c x = site p c y →
    site p c y = r ∨ site p c y = v

def touchesSite (p : Pairing n 3) (U : EdgeSet n 3) (v : Site n) :=
  ∃ e ∈ U, site p v.1 e = v

structure Chain (p : Pairing n 3) (S U : EdgeSet n 3) (r : Site n)
    (b : Bool) (x : Stub n 3) : Prop where
  sub : U ⊆ S
  edge : x ∈ S
  fresh : x ∉ U
  cut : cutsAt p S U r (site p b x)
  root : touchesSite p U r ∨ site p b x = r
  tip : touchesSite p U (site p b x) ∨ site p b x = r

theorem fill_site (hs : Circuit p S) (h : Chain p S U r b x)
    (hy : y ∈ S) (hf : y ∉ insert x U) {c : Bool}
    (ht : touchesSite p U (site p c x)) (he : site p c y = site p c x) : False := by
  obtain ⟨z,hz,hz'⟩ := ht
  have hz'' : z ≠ x := fun e => h.fresh (e ▸ hz)
  have hy' : y ≠ x := fun e => hf (mem_insert.mpr (.inl e))
  have hw := site_unique hs h.edge hy (h.sub hz) hy' hz'' he hz'
  exact hf (mem_insert_of_mem (hw.symm ▸ hz))

theorem extend_cut (hs : Circuit p S) (h : Chain p S U r b x) :
    cutsAt p S (insert x U) r (site p (!b) x) := by
  intro c z y hz hy hf he
  have close (hh : site p c y = site p b x) : site p c y = r := by
    have hcb : c = b := congrArg Prod.fst hh
    subst c
    rcases h.tip with ht|ht
    · exact (fill_site hs h hy hf ht hh).elim
    exact hh.trans ht
  rcases mem_insert.mp hz with rfl|hz
  · by_cases hcb : c = b
    · subst c
      exact .inl (close he.symm)
    have : c = !b := by cases c <;> cases b <;> first | rfl | exact (hcb rfl).elim
    rw [← this]
    exact .inr he.symm
  exact .inl ((h.cut c z y hz hy (fun hy => hf (mem_insert_of_mem hy)) he).elim id close)

theorem loop_done (hs : Circuit p S) (h : Chain p S U r b x) (hr : site p (!b) x = r) :
    insert x U = S := by
  refine sealed hs ((show insert x U ⊆ S from fun _ hx => (mem_insert.mp hx).elim (fun e => e.symm ▸ h.edge) (fun hh => h.sub hh))) ⟨x,mem_insert_self ..⟩ ?_
  intro c z y hz hy hf he
  have hh : site p c y = site p (!b) x :=
    (extend_cut hs h c z y hz hy hf he).elim (fun e => e.trans hr.symm) id
  have hcb : c = (!b) := congrArg Prod.fst hh
  subst c
  refine fill_site hs h hy hf ?_ hh
  rw [hr]
  exact h.root.resolve_right fun he => opposite p b x (hr.trans he.symm)

theorem chain_next (hs : Circuit p S) (h : Chain p S U r b x)
    (hr : site p (!b) x ≠ r) :
    ∃ y, site p (!b) y = site p (!b) x ∧ Chain p S (insert x U) r (!b) y := by
  obtain ⟨y,hy,hne,he⟩ := site_next hs h.edge (!b)
  have hf : y ∉ U := by
    intro H
    exact (h.cut (!b) y x H h.edge h.fresh he).elim hr (opposite _ _ _)
  refine ⟨y,he,(show insert x U ⊆ S from fun _ hx => (mem_insert.mp hx).elim (fun e => e.symm ▸ h.edge) (fun hh => h.sub hh)),hy,?_,?_,.inl ?_,.inl ?_⟩
  · exact fun hy => (mem_insert.mp hy).elim hne hf
  · rw [he]
    exact extend_cut hs h
  · rcases h.root with ⟨z,hz,he'⟩|he'
    · exact ⟨z,mem_insert_of_mem hz,he'⟩
    rw [← he']
    exact ⟨x,mem_insert_self ..,rfl⟩
  rw [he]
  exact ⟨x,mem_insert_self ..,rfl⟩

end Window
end Virial.RandomMatching.Connected
