import Virial.RandomConnectedOpenChain
import Virial.RandomConnectedBitCount

/-!
# A full physical reading from any specified left edge, including double edges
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

def atEdge (p : Pairing n 3) (b : Bool) (x : Stub n 3) : Port n := (b,sheet p b x)

theorem step_edge (h : site p (!b) y = site p (!b) x) (hn : y ≠ x) :
    ∃ c, advance (atEdge p b x) (look b p (sheet p b x)) c = atEdge p (!b) y := by
  have he : look b p (sheet p b x) = sheet p (!b) x := by cases b <;> simp [look,sheet]
  have hd : (sheet p (!b) x).2 ≠ (sheet p (!b) y).2 :=
    fun e => hn ((sheet p (!b)).injective (Prod.ext (congrArg Prod.snd h) e.symm))
  have hw : ∀ i j : Fin 3, i ≠ j → ∃ c, pivot i c = j := by decide
  obtain ⟨c,hc⟩ := hw _ _ hd
  rw [he]
  exact ⟨c,Prod.ext rfl (Prod.ext (congrArg Prod.snd h.symm) hc)⟩

theorem trail_head (c : Bool) (l : List Bool) :
    trail p (atEdge p b x) (c::l) =
      insert x (trail p (advance (atEdge p b x) (look b p (sheet p b x)) c) l) := by
  have he : sourceOf p (atEdge p b x) = x := by cases b <;> simp [sourceOf,atEdge,sheet]
  rw [trail,he] <;> rfl

theorem chain_walk (hs : Circuit p S) (h : Chain p S U r b x) (j : ℕ)
    (hj : S.card = U.card+j) :
    ∃ l : List Bool, l.length = j ∧ U ∪ trail p (atEdge p b x) l = S := by
  induction j generalizing U b x with
  | zero =>
    have hu := eq_of_subset_of_card_le h.sub (by omega)
    exact (h.fresh (hu.symm ▸ h.edge)).elim
  | succ j ih =>
    have he := card_insert_of_notMem h.fresh
    by_cases hr : site p (!b) x = r
    · have hd := loop_done hs h hr
      rw [hd] at he
      refine ⟨[false],by simp; omega,?_⟩
      rw [trail_head,trail,← hd]
      ext e
      simp [or_comm]
    obtain ⟨y,hy,hn⟩ := chain_next hs h hr
    obtain ⟨c,hc⟩ := step_edge hy (fun e => hn.fresh (mem_insert.mpr (.inl e)))
    obtain ⟨l,hl,hw⟩ := ih hn (by omega)
    refine ⟨c::l,by simp [hl],?_⟩
    rw [trail_head,hc,← hw]
    ext e
    simp only [mem_union,mem_insert]
    tauto

theorem circuit_walk (hs : Circuit p S) (hx : x ∈ S) :
    ∃ l : List Bool, l.length = S.card ∧ trail p (false,x) l = S := by
  have hh : Chain p S ∅ (site p false x) false x :=
    ⟨empty_subset _,hx,notMem_empty _,by simp [cutsAt],.inr rfl,.inr rfl⟩
  obtain ⟨l,hl,he⟩ := chain_walk hs hh S.card (by simp)
  rw [empty_union] at he
  exact ⟨l,hl,he⟩

end Window
end Virial.RandomMatching.Connected
