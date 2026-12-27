import Virial.ReturnFork

/-!
# Propagation across a fresh block of the physical graph
-/
noncomputable section
namespace Virial.FirstReturn
open Crystal Spectral

structure Reference (M : Model) (n : ℕ) : Prop where
  root : M.z*M.G = 1 + M.G*M.h + n*(M.G*M.v 1)
  entry : M.z*M.h = 1 + n*(M.h*M.v 1)
  step : ∀ j : ℕ, j+1 < 2*n →
    M.z*M.v (j+1) = 1 + M.v (j+1)*M.h +
      ((n-(j+2)/2 : ℕ) : ℂ) * (M.v (j+1)*M.v (j+2))

variable {X : Type*} [DecidableEq X] {n : ℕ} {w : Wiring X n}
  {r : Port X n} {l : List (Port X n)} {M : Model} {U : TreeSpace (Port X n)}
  {S : Finset (Center X)} {D : Port X n → Disk} {c : Center X}

/-- Older centers are frozen during all internal paths in the fresh block. -/
structure History (M : Model) (r : Port X n) (l : List (Port X n))
    (S : Finset (Center X)) (D : Port X n → Disk) (c : Center X) : Prop where
  fresh : c ∉ S
  all : ∀ y ∈ seen r l, ctr y ∈ S ∨ ctr y = c
  clean : ∀ y, ctr y ∉ S → D y = 0
  fixed : ∀ y, ctr y ∈ S → ticket M r l y = D y

theorem History.take (H : History M r l S D c) (i : Color n) :
    History M r (site c i::l) S D c := by
  refine ⟨H.fresh, ?_, H.clean, ?_⟩
  · intro y hy
    rw [seen_step] at hy
    rcases Finset.mem_insert.mp hy with rfl|ht
    · exact Or.inr rfl
    exact H.all y ht
  · intro y hy
    exact (ticket_away M (show ctr (site c i) ≠ ctr y from
      fun he => H.fresh (by rw [← he] at hy; exact hy)) _ _).trans (H.fixed y hy)

/-- At an internal endpoint the bridge charge must be common to all
paths ending at that label. Its proof may use the full path history. -/
def Exits (M : Model) (w : Wiring X n) (r : Port X n) (U : TreeSpace (Port X n))
    (S : Finset (Center X)) (D : Port X n → Disk) (c : Center X) (d : Color n → Disk) :=
  ∀ l i, Valid w.graph r l → tip r l = site c i → History M r l S D c →
    Passage r l c false → Bridge M w r U l (d i)

def internal (v : ℕ → ℂ) (m j : ℕ) (s t : Finset (Color n)) (d : Color n → Disk) :=
  collect (turns v m j s.card t.card) s t d

/-- Sum all actual continuations, deleting each internal port as it is
visited. This is where the exit multiplicities enter the resolvent bound. -/
theorem Solution.expand (hu : Solution (children w.graph r) M.z U) (ref : Reference M n)
    {d : Color n → Disk} (hex : Exits M w r U S D c d)
    (m j : ℕ) (i : Color n) (hv : Valid w.graph r l) (ht : tip r l = site c i)
    (H : History M r l S D c) (hm : j+m = 2*n-1)
    (hs : (free r l c (!i.1)).card = n-(j+1)/2)
    (hq : (free r l c i.1).card = n-1-j/2)
    (p f h : ℂ) (e : Disk)
    (hp : Pays M.z.im h (external w r U l) (U l) f e)
    (hf : M.z*f = p + f*h + (free r l c (!i.1)).card*(f*M.v (j+1))) :
    Cover (U l) (prior (children w.graph r) U l) f p
      (scale f (e + internal M.v m j (free r l c (!i.1)) (free r l c i.1) d)) := by
  induction m generalizing l j i p f h e with
  | zero =>
    have hnil : free r l c (!i.1) = ∅ := Finset.card_eq_zero.mp (by omega)
    have ht0 : internal M.v 0 j (free r l c (!i.1)) (free r l c i.1) d = 0 := by
      simp [internal, collect, turns]
    rw [ht0, add_zero]
    have hstep := Pays.fork (free r l c (!i.1)) (fun k => U (site c k::l))
      (fun _ => 0) hp hu.upper (hu.unfold_site hv ht) hf
      (by rw [hnil]; simp)
    simpa using hstep
  | succ m ih =>
    unfold internal
    rw [collect_step, scale_add, scale_sum]
    refine Pays.fork _ (fun k => U (site c k::l)) _ hp hu.upper
      (hu.unfold_site hv ht) hf ?_
    intro k hk
    obtain ⟨hb, _⟩ := mem_free.mp hk
    have hx : site c k ∈ children w.graph r l := by
      rw [children_eq hv ht]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk)
    have hv' := mem_children.mp hx
    have hh := H.take k
    have hp' := hex _ k hv' rfl hh (passage_internal ht k hb) (f*M.v (j+1))
    have h₁ : free r (site c k::l) c (!k.1) = free r l c i.1 := by
      rw [free_other, hb, Bool.not_not]
    have h₂ : free r (site c k::l) c k.1 = (free r l c (!i.1)).erase k := by
      rw [free_take, hb]
    have h₃ : (free r (site c k::l) c (!k.1)).card = n-(j+2)/2 := by rw [h₁]; omega
    have hr : M.z*(f*M.v (j+1)) = f + f*M.v (j+1)*M.h +
        (free r (site c k::l) c (!k.1)).card*(f*M.v (j+1)*M.v (j+2)) := by
      rw [h₃]
      linear_combination f * ref.step j (by omega)
    have hi := ih (j+1) k hv' rfl hh (by omega) h₃
      (by rw [h₂, Finset.card_erase_of_mem hk]; omega)
      f (f*M.v (j+1)) M.h (d k) hp' hr
    rw [prior_child hx, internal, h₁, h₂, Finset.card_erase_of_mem hk] at hi
    rw [scale_scale]
    exact hi

end Virial.FirstReturn
