import Virial.RandomLiftProjection
import Virial.RandomLiftFit

/-! Construct the census from the local definition of a lift. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Virial.RandomMatching.Inverse.Lift
open Estimation Bass Stein Forcing

variable {n r N D k : ℕ} [NeZero k] {F : Base r} {u v : Stub n r → Fin D}
  {P : Law (Pairing n r)} {A : ℝ}

namespace Ports
variable (B : Ports F N u v) (h : Uniform P u v N)

def edges (b : Fin k → Row n) := univ.image fun i => B.L (markEdge b i)

include h in
theorem completion (b : Fin k → Row n) :
    ∃ t : Pairing n r, (∀ x, v (t x) = u x) ∧ (B.legal b → B.present t b) := by
  by_cases hb : B.legal b
  · obtain ⟨t,ht,he⟩ := h.complete _ _ (left_inj hb) (right_inj hb)
      (fun i => B.compatible (hb.2.1 i))
    exact ⟨t,ht,fun _ => he⟩
  · obtain ⟨t,ht⟩ := h.exists_perm
    exact ⟨t,ht,fun hh => (hb hh).elim⟩

theorem agrees {b : Fin k → Row n} {p t : Pairing n r} (ht : B.present t b) :
    Fits (word t (B.edges b)) p ↔ B.present p b := by
  rw [word_fits_iff]
  constructor
  · intro he i
    exact (he _ (mem_image_of_mem _ (mem_univ i))).trans (ht i)
  · intro hp x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (hp i).trans (ht i).symm

def census (k : ℕ) [NeZero k] : Census u v N k (tours F.graph k) where
  sheets := B.good
  distinct a _ z hz := B.distinct a z hz
  mask a z := B.edges (B.marked a z)
  perm a z := (B.completion h (B.marked a z)).choose
  card a ha z hz := by
    rw [edges,card_image_of_injective _ (left_inj (legal_mark ha hz)),card_univ,Fintype.card_fin]
  typed a _ z _ := (B.completion h (B.marked a z)).choose_spec.1
  count p hp := by
    have hs : SimplePair p := by
      intro x i j he
      change (p (x,i)).1 = (p (x,j)).1 at he
      apply B.separated x (p (x,j)).1 i j (p (x,i)).2 (p (x,j)).2
      · rw [← he]
        exact (hp _).symm
      · exact (hp _).symm
    rw [← reading_count p hs, B.projected_count hp k]
    refine sum_congr rfl fun a ha => sum_congr rfl fun z hz => ?_
    have hfit := (B.completion h (B.marked a z)).choose_spec.2 (legal_mark ha hz)
    rw [B.agrees hfit]

include B h in
theorem certified (hs : 2*(n:ℝ) ≤ A*N) (hg : (Fintype.card F.graph.Dart:ℝ) ≤ A) :
    Certified F P A :=
  ⟨hg,N,D,u,v,h,B.separated,hs,fun _ => ⟨B.census h _⟩⟩

end Ports

/-- The random lift is specified solely by its local ports, sheets and
the uniform distribution on label-respecting bijections. -/
def IsLift (F : Base r) (P : Law (Pairing n r)) :=
  ∃ (N D : ℕ) (u v : Stub n r → Fin D), Uniform P u v N ∧ Nonempty (Ports F N u v)

def constant (F : Base r) : ℝ := F.order + (Fintype.card F.graph.Dart:ℝ)

theorem IsLift.certified (h : IsLift F P) : Certified F P (constant F) := by
  obtain ⟨N,D,u,v,hp,⟨B⟩⟩ := h
  have he : 2*n = F.order*N := by
    simpa [Row,two_mul] using Fintype.card_congr B.chart
  apply B.certified hp
  · have hle : (F.order:ℝ) ≤ constant F := le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact le_trans (by exact_mod_cast he.le) (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg N))
  · exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem lift_cover {l : Filter ℕ} {law : (n : ℕ) → Law (Pairing n r)}
    (hl : l ≤ atTop) (hd : 3 ≤ r) (hp : ∀ᶠ n in l, IsLift F (law n)) :
    CoverInput law (model hd F) l := by
  exact certified_cover (A := constant F) hl hd (by unfold constant; positivity)
    (hp.mono fun _ h => h.certified)

theorem random_lift_recovery {l : Filter ℕ} {law : (n : ℕ) → Law (Pairing n r)}
    {order : ℕ → ℕ} (hd : 3 ≤ r) (hl : l ≤ atTop)
    (H : ℕ → Base r) (j : ℕ) (hg : Tendsto order l atTop)
    (hk : Tendsto (fun n => (order n:ℝ)/n) l (𝓝 0)) (hp : ∀ᶠ n in l, IsLift (H j) (law n)) :
    Tendsto (fun n => error (fun i => (H i).characteristic) (fun i => model hd (H i))
      (range (n+1)) j (law n) (order n) (depth n r (order n))
        (fun p => observation p (order n))) l (𝓝 0) :=
  recover_polynomial hd hl H j hg hk (lift_cover hl hd hp)


end Virial.RandomMatching.Inverse.Lift
