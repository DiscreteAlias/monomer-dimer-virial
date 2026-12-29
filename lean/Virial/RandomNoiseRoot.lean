import Virial.RandomNoiseTurns

/-! Every word with fresh vertices gives a circuit prescription and
a distinguished left stub. This representation is injective. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Noise
open Estimation Lift

open Stein Forcing
open scoped Fin.NatCast
variable {n r k : ℕ}

variable {s t u v : Side n r k} {p : Pairing n r}

theorem same_turn {i : Fin k} (hs : fresh s) (he : slots s = slots t)
    (hx : enter (s i) = enter (t i)) : s i = t i := by
  have hh : leave (t i) ∈ slots s := by
    rw [he]; exact mem_slots.mpr ⟨i,Or.inr rfl⟩
  have hg := (row_unique hs hh (i := i) (congrArg (fun x : Stub n r => x.1) hx.symm)).resolve_left
    (fun h => enter_ne _ (hx.symm.trans h.symm))
  exact Prod.ext (congrArg (fun x : Stub n r => x.1) hx) (Subtype.ext (Prod.ext
    (congrArg (fun x : Stub n r => x.2) hx) (congrArg (fun x : Stub n r => x.2) hg.symm)))

theorem same_back {i : Fin k} (hs : fresh s) (he : slots s = slots t)
    (hx : leave (s i) = leave (t i)) : enter (s i) = enter (t i) := by
  have hh : enter (t i) ∈ slots s := by
    rw [he]; exact mem_slots.mpr ⟨i,Or.inl rfl⟩
  exact ((row_unique hs hh (i := i) (congrArg (fun x : Stub n r => x.1) hx.symm)).resolve_right
    (fun h => enter_ne _ (h.trans hx))).symm

variable [NeZero k]

theorem rooted (hs : fresh s) (ht : fresh t) (h : runs p s t) (h' : runs p u v)
    (he : slots s = slots u) (hx : enter (s 0) = enter (u 0)) : s = u ∧ t = v := by
  have he' : slots t = slots v := by rw [← runs_image h,← runs_image h',he]
  have next (i : Fin k) (hi : enter (s i) = enter (u i)) : t i = v i := by
    apply same_turn ht he'
    rw [← (h i).1,← (h' i).1,hi]
  have all (j : ℕ) : enter (s j) = enter (u j) := by
    induction j with
    | zero => simpa using hx
    | succ j ih =>
      rw [Nat.cast_succ]
      apply same_back hs he
      apply p.injective
      rw [(h _).2,(h' _).2,next j ih]
  have eq (i : Fin k) : enter (s i) = enter (u i) := by simpa using all i.val
  exact ⟨funext fun i => same_turn hs he (eq i),funext fun i => next i (eq i)⟩

def shift (k : ℕ) [NeZero k] : Equiv.Perm (Fin k ⊕ Fin k) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.addRight (1 : Fin k))

theorem feasible (hs : fresh s) (ht : fresh t) : ∃ p, runs p s t := by
  let f := fun _ : Stub n r => (0 : Fin 1)
  let h : (types f f).Nonempty := ⟨Equiv.refl _,typed.mpr (fun _ => rfl)⟩
  have hu : Uniform (flatLaw f f h) f f (n*r) :=
    ⟨fun y => by simp [f,Stub],_,fun _ => rfl⟩
  obtain ⟨p,_,hp⟩ := hu.complete (ends s ∘ shift k) (ends t)
    ((ends_inj hs).comp (shift k).injective) (ends_inj ht) (fun _ => rfl)
  exact ⟨p,fun i => ⟨hp (.inl i),hp (.inr i)⟩⟩

def realize (s t : Side n r k) : Pairing n r :=
  if h : fresh s ∧ fresh t then (feasible h.1 h.2).choose else Equiv.refl _

theorem realized (hs : fresh s) (ht : fresh t) : runs (realize s t) s t := by
  rw [realize,dif_pos (And.intro hs ht)]
  exact (feasible hs ht).choose_spec

def spec (s t : Side n r k) := word (realize s t) (slots s)

theorem fits_spec (hs : fresh s) (ht : fresh t) :
    Fits (spec s t) p ↔ runs p s t := by
  have h := realized hs ht
  rw [spec,word_fits_iff]
  constructor
  · intro H i
    exact ⟨(H _ (mem_slots.mpr ⟨i,Or.inl rfl⟩)).trans (h i).1,
      (H _ (mem_slots.mpr ⟨i+1,Or.inr rfl⟩)).trans (h i).2⟩
  · intro H x hx
    obtain ⟨i,rfl|rfl⟩ := mem_slots.mp hx
    · rw [(h i).1,(H i).1]
    · simpa using (H (i-1)).2.trans (h (i-1)).2.symm

theorem spec_inj (hs : fresh s) (ht : fresh t) (hu : fresh u) (hv : fresh v)
    (he : spec s t = spec u v) (hx : enter (s 0) = enter (u 0)) : s = u ∧ t = v := by
  have hf : Fits (spec u v) (realize s t) := by rw [← he]; exact word_self _ _
  have hw := congrArg keys he
  simp only [spec,keys_word] at hw
  exact rooted hs ht (realized hs ht) ((fits_spec hu hv).mp hf) hw hx

end Virial.RandomMatching.Inverse.Noise
