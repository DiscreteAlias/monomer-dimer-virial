import Virial.RandomBicycleRigid

noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Slide
open Inverse.Bass Inverse.Lift

variable {n N t : ℕ} {F : Base 9} {C : Chart F n N} {a : Joint n}

def index (a : Joint n) : Fin (sites a).card ≃ ↥(sites a) :=
  (Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_fin])).symm

def valid (C : Chart F n N) (a : Joint n) :=
  choices ((shared a).image C.coords) (coordinates C a)

def fixes (g : Slide C) (a : Joint n) := ∀ x ∈ shared a, g.act x = x

def record (g : Slide C) (a : Joint n) : Fin (sites a).card → Fin N :=
  fun i => C.sheet (g.act (index a i))

theorem signature (g : Slide C) (a : Joint n) (i : Fin (sites a).card) :
    (coordinates C a i,record g a i) = C.coords (g.act (index a i)) :=
  Prod.ext (g.fixed _).symm rfl

theorem valid_record {g : Slide C} (hg : fixes g a) : record g a ∈ valid C a := by
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · intro i j he
    change (coordinates C a i,record g a i) = (coordinates C a j,record g a j) at he
    rw [signature,signature] at he
    exact (index a).injective (Subtype.ext (g.act.injective (C.coords.injective he)))
  · intro i hi
    rw [signature] at hi
    obtain ⟨x,hx,he⟩ := mem_image.mp hi
    have he' := g.act.injective ((hg x hx).trans (C.coords.injective he))
    exact (mem_sdiff.mp (index a i).property).2 (by rw [← he']; exact hx)

theorem shared_in (a : Joint n) : shared a ⊆ world a :=
  inter_subset_left.trans (vertices_mono _ subset_union_left)

theorem realize {z : Fin (sites a).card → Fin N} (hz : z ∈ valid C a) :
    ∃ g : Slide C, fixes g a ∧ record g a = z := by
  obtain ⟨_,hi,hu⟩ := mem_filter.mp hz
  let f (x : Vertex n) : Vertex n := if h : x ∈ sites a then
    C.coords.symm (C.vertex x,z ((index a).symm ⟨x,h⟩)) else x
  have he (i : Fin (sites a).card) :
      C.coords (f (index a i)) = (coordinates C a i,z i) := by
    simp only [f,dif_pos (index a i).property,Subtype.coe_eta,
      Equiv.symm_apply_apply,Equiv.apply_symm_apply]
    <;> rfl
  have ho (x : Vertex n) (hx : x ∈ shared a) : f x = x := by
    exact dif_neg (fun hh => (mem_sdiff.mp hh).2 hx)
  have hm {x y : Vertex n} (hx : x ∈ sites a) (hy : y ∈ shared a) (h : f x = f y) :
      False := by
    obtain ⟨i,hi'⟩ := (index a).surjective ⟨x,hx⟩
    have h1 : (index a i).val = x := congrArg Subtype.val hi'
    apply hu i
    rw [← he,h1,h,ho y hy]
    exact mem_image_of_mem _ hy

  have hf (x : Vertex n) (_ : x ∈ world a) : C.vertex (f x) = C.vertex x := by
    unfold f
    split
    · simp [Chart.vertex]
    · rfl
  have hIn (x : Vertex n) (hx : x ∈ world a) (y : Vertex n) (hy : y ∈ world a)
      (h : f x = f y) : x = y := by
    by_cases h1 : x ∈ shared a
    · by_cases h2 : y ∈ shared a
      · rwa [ho x h1,ho y h2] at h
      exact False.elim (hm (mem_sdiff.mpr ⟨hy,h2⟩) h1 h.symm)
    have h3 : x ∈ sites a := mem_sdiff.mpr ⟨hx,h1⟩
    by_cases h2 : y ∈ shared a
    · exact False.elim (hm h3 h2 h)
    have h4 : y ∈ sites a := mem_sdiff.mpr ⟨hy,h2⟩
    obtain ⟨i,hi'⟩ := (index a).surjective ⟨x,h3⟩
    obtain ⟨j,hj'⟩ := (index a).surjective ⟨y,h4⟩
    have hi₁ : (index a i).val = x := congrArg Subtype.val hi'
    have hj₁ : (index a j).val = y := congrArg Subtype.val hj'
    have hij : i = j := by
      apply hi
      exact (he i).symm.trans ((by rw [hi₁,hj₁,h] :
        C.coords (f (index a i)) = C.coords (f (index a j))).trans (he j))
    rw [← hi₁,← hj₁,hij]
  obtain ⟨g,hg⟩ := extend C (world a) f hf hIn
  refine ⟨g,fun x hx => (hg x (shared_in a hx)).trans (ho x hx),?_⟩
  funext i
  have hh : (index a i).val ∈ world a := (mem_sdiff.mp (index a i).property).1
  change C.sheet (g.act (index a i)) = z i
  rw [hg _ hh]
  exact congrArg Prod.snd (he i)

end Virial.RandomMatching.Bicycle.Slide
