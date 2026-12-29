import Virial.RandomBicycleAssign

/-! The fibre of a projected ordered pair is in bijection with the
simultaneously valid assignments of the new sites. -/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Bicycle.Slide
open Inverse.Bass Inverse.Lift Explore

variable {n N t : ℕ} {F : Base 9} {C : Chart F n N} {a b : Joint n}

def clones (C : Chart F n N) (a : Joint n) : Finset (Joint n) :=
  univ.filter fun b => ∃ g : Slide C, fixes g a ∧ g.paint a = b

theorem mem_clones : b ∈ clones C a ↔ ∃ g : Slide C, fixes g a ∧ g.paint a = b := by
  simp only [clones,mem_filter,mem_univ,true_and]

theorem paint_agree {g k : Slide C}
    (hg : fixes g a) (hk : fixes k a) (he : record g a = record k a) :
    g.paint a = k.paint a := by
  have hw (x : Vertex n) (hx : x ∈ world a) : g.act x = k.act x := by
    by_cases h : x ∈ shared a
    · exact (hg _ h).trans (hk _ h).symm
    have hs : x ∈ sites a := mem_sdiff.mpr ⟨hx,h⟩
    obtain ⟨i,hi⟩ := (index a).surjective ⟨x,hs⟩
    have hi' : (index a i).val = x := congrArg Subtype.val hi
    apply C.coords.injective
    rw [← hi',← signature,← signature,he]
  let s := a.1.1 ∪ a.1.2
  have hl (i : Stub n) (hi : i ∈ s) : stubs g.left i = stubs k.left i := by
    have hh := hw _ (left_vertex a.2 hi)
    change Sum.inl (g.left i.1) = (Sum.inl (k.left i.1) : Vertex n) at hh
    exact Prod.ext (Sum.inl.inj hh) rfl
  have hr (i : Stub n) (hi : i ∈ s) : stubs g.right (a.2 i) = stubs k.right (a.2 i) := by
    have hh := hw _ (right_vertex a.2 hi)
    change Sum.inr (g.right (a.2 i).1) = (Sum.inr (k.right (a.2 i).1) : Vertex n) at hh
    exact Prod.ext (Sum.inr.inj hh) rfl
  have h1 : a.1.1.image (stubs g.left) = a.1.1.image (stubs k.left) :=
    image_congr fun _ hi => hl _ (mem_union_left _ hi)
  have h2 : a.1.2.image (stubs g.left) = a.1.2.image (stubs k.left) :=
    image_congr fun _ hi => hl _ (mem_union_right _ hi)
  refine Prod.ext (Prod.ext h1 h2) ?_
  change cut (s.image (stubs g.left)) (rename g.left g.right a.2) =
    cut (s.image (stubs k.left)) (rename k.left k.right a.2)
  rw [image_congr hl]
  apply cut_congr
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  rw [renamed_apply,← hl i hi,renamed_apply,hr i hi]

theorem record_agree {g k : Slide C} (ht : a ∈ twoTable t critical)
    (hg : fixes g a) (hk : fixes k a) (he : g.paint a = k.paint a) :
    record g a = record k a := by
  have hh := rigid ht he (fun x hx => (hg _ hx).trans (hk _ hx).symm)
  funext i
  exact congrArg C.sheet (hh _ (mem_sdiff.mp (index a i).property).1)

theorem clones_card (C : Chart F n N) (ht : a ∈ twoTable t critical) :
    (clones C a).card = (valid C a).card := by
  have h : ∀ z ∈ valid C a, ∃ g : Slide C, fixes g a ∧ record g a = z :=
    fun _ hz => realize hz
  letI : Nonempty (Slide C) := ⟨refl C⟩
  choose! g hg hr using h
  symm
  refine card_bij (fun z _ => (g z).paint a)
    (fun z hz => mem_clones.mpr ⟨g z,hg z hz,rfl⟩) ?_ ?_
  · intro z hz w hw he
    exact (hr z hz).symm.trans ((record_agree ht (hg z hz) (hg w hw) he).trans (hr w hw))
  · intro b hb
    obtain ⟨k,hk,rfl⟩ := mem_clones.mp hb
    exact ⟨record k a,valid_record hk,
      paint_agree (hg _ (valid_record hk)) hk (hr _ (valid_record hk))⟩

theorem clone_price (C : Chart F n N) {g : Slide C} :
    bothMass N C.source C.target (g.paint a) = bothMass N C.source C.target a := by
  change baseMass N C.source C.target (joinData (g.paint a)) =
    baseMass N C.source C.target (joinData a)
  rw [join_paint]
  exact chart_move C (fun i => g.fixed (.inl i)) (fun i => g.fixed (.inr i)) _

theorem clone_sum (C : Chart F n N) (ht : a ∈ twoTable t critical) :
    correction C a * (∑ b ∈ clones C a, bothMass N C.source C.target b) =
      (N:ℝ)^(sites a).card * bothMass N C.source C.target a := by
  have he (b : Joint n) (hb : b ∈ clones C a) :
      bothMass N C.source C.target b = bothMass N C.source C.target a := by
    obtain ⟨g,_,rfl⟩ := mem_clones.mp hb
    exact clone_price C
  have hv : 0 < (valid C a).card := by
    refine card_pos.mpr ⟨record (refl C) a,valid_record ?_⟩
    rintro (i|i) _ <;> rfl
  have hv' : 0 < ((valid C a).card:ℝ) := by exact_mod_cast hv
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,clones_card C ht]
  change ((N:ℝ)^(sites a).card * ((valid C a).card:ℝ)⁻¹) * _ = _
  field_simp

end Virial.RandomMatching.Bicycle.Slide
