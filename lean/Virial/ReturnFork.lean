import Virial.ReturnCases
import Virial.TurnWeights

/-! Combining the bridge residual with all internal continuations at a site. -/
noncomputable section
namespace Virial.FirstReturn
open Crystal Spectral

def Safe (e : Disk) := ‖e.1‖ ≤ e.2

theorem safe_zero : Safe 0 := by simp [Safe]

theorem Safe.scale_left {e : Disk} (he : Safe e) (x : ℂ) : Safe (scale x e) := by
  simp only [Safe, scale, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

/-- The parent atom is charged at the same time as the external subtree.
The auxiliary zero child represents an absent bridge. -/
def Pays (η : ℝ) (h x u f : ℂ) (d : Disk) : Prop :=
  ∃ a q e, Cover x u (f*a) f (scale f q) ∧ Safe e ∧ d = atom η 1 (h-a) + q + e

variable {u x f h a : ℂ} {η : ℝ} {d : Disk}

theorem Pays.weaken (hp : Pays η h x u f d) {e : Disk} (he : Safe e) :
    Pays η h x u f (d+e) := by
  obtain ⟨a,q,b,hc,hb,rfl⟩ := hp
  refine ⟨a,q,b+e,hc,?_,add_assoc _ _ _⟩
  exact (norm_add_le _ _).trans (add_le_add hb he)

theorem Pays.round (hp : Pays η h x u f d) (M : Model) :
    Pays η h x u f (M.round d) := by
  unfold Model.round
  split
  · exact hp
  · have he : Safe (-d.1, ‖d.1‖) := (norm_neg _).le
    have hw := hp.weaken he
    rwa [show d + (-d.1, ‖d.1‖) = ((0,size d) : Disk) by
      apply Prod.ext <;> simp [size, add_comm]] at hw

theorem Pays.fresh (hc : Cover x u (f*h) f (scale f d)) :
    Pays η h x u f d := by
  have he : atom η 1 0 = 0 := by apply Prod.ext <;> simp [atom]
  exact ⟨h,d,0,hc,safe_zero,by simp [he]⟩

theorem Pays.none (z h u f : ℂ) :
    Pays z.im h 0 u f (missing z h) := by
  refine ⟨0,0,0,?_,safe_zero,by simp [missing]⟩
  simp [Cover, scale, flow]

theorem Pays.fork {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (children : ι → ℂ) (fees : ι → Disk) {z b p : ℂ}
    (hp : Pays z.im h x u f d)
    (hz : 0 < z.im) (hu : z*u = x + p + ∑ i ∈ s, children i)
    {g : ℂ} (hf : z*f = g + f*h + s.card*(f*b))
    (hc : ∀ i ∈ s, Cover (children i) u (f*b) f (fees i)) :
    Cover u p f g (scale f d + ∑ i ∈ s, fees i) := by
  obtain ⟨a,q,e,ha,he,rfl⟩ := hp
  let S := insert (Option.none : Option ι) (s.image some)
  let U : Option ι → ℂ := fun i => i.elim x children
  let B : Option ι → ℂ := fun i => i.elim (f*a) (fun _ => f*b)
  let E : Option ι → Disk := fun i => i.elim (scale f q) fees
  have hsum {R : Type*} [AddCommMonoid R] (v : R) (w : ι → R) :
      ∑ i ∈ S, i.elim v w = v + ∑ i ∈ s, w i := by
    unfold S
    rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ he => Option.some.inj he)]
    rfl
  have hu' : z*u = p + ∑ i ∈ S, U i := by
    unfold U
    rw [hsum, hu]
    ring
  have hf' : z*f = g + (∑ i ∈ S, B i) + f*(h-a) := by
    unfold B
    rw [hsum, hf, Finset.sum_const, nsmul_eq_mul]
    ring
  have hs : ∀ i ∈ S, Cover (U i) u (B i) f (E i) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact hc j hj
  have hh := (Cover.node S U B E hz hu' hf' hs).enlarge (he.scale_left f)
  unfold E at hh
  rw [hsum] at hh
  rw [scale_add, scale_add, scale_atom, mul_one, add_right_comm _ (scale f e),
    add_assoc _ (scale f q)]
  exact hh

variable {X : Type*} [DecidableEq X] {n : ℕ} {w : Wiring X n}
  {r : Port X n} {l : List (Port X n)} {M : Model} {U : TreeSpace (Port X n)}

def external (w : Wiring X n) (r : Port X n) (U : TreeSpace (Port X n))
    (l : List (Port X n)) :=
  let y := w.mate (tip r l)
  if y ∈ seen r l then 0 else U (y::l)

def Bridge (M : Model) (w : Wiring X n) (r : Port X n) (U : TreeSpace (Port X n))
    (l : List (Port X n)) (d : Disk) :=
  ∀ f, Pays M.z.im M.h (external w r U l) (U l) f d

theorem Solution.crossing (hu : Solution (children w.graph r) M.z U)
    (hv : Valid w.graph r l) :
    Bridge M w r U l (ticket M r l (w.mate (tip r l))) := by
  let y := w.mate (tip r l)
  intro f
  change Pays _ _ (if y ∈ seen r l then 0 else U (y::l)) _ _ (ticket M r l y)
  unfold ticket
  split
  · exact (Pays.none M.z M.h (U l) f).round M
  next hy =>
    have hx : y ∈ children w.graph r l := mem_children.mpr
      (by rw [Valid]; exact ⟨hv, Or.inr rfl, hy⟩)
    have hback : w.mate y ∈ seen r l := by unfold y; rw [w.twice]; exact tip_mem _ _
    have hval := mem_children.mp hx
    have ht : site (ctr y) (label y) = y := rfl
    have hg := grandchild_bound M (c:=ctr y) (i:=label y) hval hback
    have hb := hu.cut_child (degree_bound w r) (y::l) hg f M.α M.β
    have he : children w.graph r (y::l) =
        (free r l (ctr y) (!(label y).1)).image (site (ctr y)) := by
      rw [entered hval (c:=ctr y) (i:=label y) rfl
        (by rw [seen_step, ht]; exact Finset.mem_insert_of_mem hback)]
      exact congrArg (Finset.image _) (free_other r l (ctr y) (label y))
    rw [prior_child hx, he, Finset.card_image_of_injective _ (site_inj _)] at hb
    unfold Model.cost
    apply Pays.round
    exact ⟨M.α,_,0,hb,safe_zero,(add_zero _).symm⟩

theorem Solution.unfold_site (hu : Solution (children w.graph r) M.z U)
    (hv : Valid w.graph r l) {c : Center X} {i : Color n} (ht : tip r l = site c i) :
    M.z*U l = external w r U l + prior (children w.graph r) U l +
      ∑ j ∈ free r l c (!i.1), U (site c j :: l) := by
  have hn : w.mate (site c i) ∉ (free r l c (!i.1)).image (site c) := by
    intro ha
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp ha
    exact mate_ne w (site c i) (by rw [← he]; rfl)
  rw [hu.eqn, children_eq hv ht]
  simp only [external, ht]
  split
  · rw [Finset.union_empty, Finset.sum_image (site_inj c).injOn, zero_add]
  · rw [Finset.union_comm, Finset.singleton_union, Finset.sum_insert hn,
      Finset.sum_image (site_inj c).injOn]
    ring

end Virial.FirstReturn
