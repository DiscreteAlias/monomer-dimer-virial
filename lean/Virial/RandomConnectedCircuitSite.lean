import Virial.RandomConnectedFootprint

/-!
# Physical rows of a circuit have exactly one continuation
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

open Search
variable {n : ℕ} {p : Pairing n 3} {S U : EdgeSet n 3} {x y z : Stub n 3}
abbrev Site (n : ℕ) := Bool × Fin n

def sheet (p : Pairing n 3) (b : Bool) : Pairing n 3 :=
  if b then p else Equiv.refl _

def site (p : Pairing n 3) (b : Bool) (x : Stub n 3) : Site n :=
  (b,(sheet p b x).1)

theorem opposite (p : Pairing n 3) (b : Bool) (x : Stub n 3) :
    site p (!b) x ≠ site p b x := by cases b <;> simp [site]

theorem sheet_rows (hs : Circuit p S) (b : Bool) :
    DoubleRows (S.image (sheet p b)) := by
  cases b
  · simpa [sheet] using hs.doubleRows.1
  exact hs.doubleRows.2

theorem site_next (hs : Circuit p S) (hx : x ∈ S) (b : Bool) :
    ∃ y ∈ S, y ≠ x ∧ site p b y = site p b x := by
  by_contra! h
  let f := sheet p b
  have he : (S.image f).filter (fun z => z.1 = (f x).1) = {f x} := by
    ext z
    simp only [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hz,he⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      by_cases hxy : y = x
      · rw [hxy]
      exact (h y hy hxy (Prod.ext rfl he)).elim
    rintro rfl
    exact ⟨mem_image_of_mem f hx,rfl⟩
  have hd : DoubleRows (S.image f) := sheet_rows hs b
  have hh := hd (f x).1
  rw [he,card_singleton] at hh
  omega

theorem site_unique (hs : Circuit p S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : y ≠ x) (hxz : z ≠ x) {b : Bool}
    (hey : site p b y = site p b x) (hez : site p b z = site p b x) : y = z := by
  by_contra h
  let f := sheet p b
  have ha : ({f y,f z,f x} : EdgeSet n 3).card = 3 := by
    simp [f.injective.eq_iff,hxy,hxz,h]
  have hw (e) (he : e ∈ S) (hv : site p b e = site p b x) :
      f e ∈ (S.image f).filter (fun z => z.1 = (f x).1) :=
    mem_filter.mpr ⟨mem_image_of_mem f he,congrArg Prod.snd hv⟩
  have hb : ({f y,f z,f x} : EdgeSet n 3) ⊆
      (S.image f).filter (fun z => z.1 = (f x).1) := by
    intro a h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact hw _ hy hey
    · exact hw _ hz hez
    exact hw _ hx rfl
  have hd : DoubleRows (S.image f) := sheet_rows hs b
  have hh := hd (f x).1
  have := card_le_card hb
  omega

theorem sealed (hs : Circuit p S) (hu : U ⊆ S) (hn : U.Nonempty)
    (hc : ∀ b x y, x ∈ U → y ∈ S → y ∉ U → site p b x ≠ site p b y) :
    U = S := by
  have he (b : Bool) : Eligible (U.image (sheet p b)) := by
    intro i hi
    obtain ⟨z,hz⟩ := card_eq_one.mp hi
    have hmem := mem_filter.mp (show z ∈ (U.image (sheet p b)).filter (fun z => z.1 = i)
      by rw [hz]; exact mem_singleton_self _)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hmem.1
    obtain ⟨y,hy,hne,he⟩ := site_next hs (hu hx) b
    have hy' : y ∈ U := by
      by_contra hn'
      exact hc b x y hx hy hn' he.symm
    have hw : sheet p b y ∈ (U.image (sheet p b)).filter (fun z => z.1 = i) :=
      mem_filter.mpr ⟨mem_image_of_mem _ hy',(congrArg Prod.snd he).trans hmem.2⟩
    rw [hz,mem_singleton] at hw
    exact hne ((sheet p b).injective hw)
  exact hs.2.2 U hu ⟨by simpa [sheet] using he false,he true⟩ hn

end Window
end Virial.RandomMatching.Connected
