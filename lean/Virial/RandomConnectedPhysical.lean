import Virial.RandomConnectedPorts

/-!
# Physical two-ended paths with distinguished terminal slots

An arm records each incoming slot and one of its two distinct exits.
Its last exit is reserved for the middle edge. The two arms are ordered
by their starting slots. All tests here concern actual slots and vertices.
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

variable {n : ℕ}
abbrev Arm (n : ℕ) := Plan (Port n)
abbrev Step (n : ℕ) := Port n × Port n
abbrev Links (n : ℕ) := List (Step n)

def vertex (x : Port n) := (x.1,x.2.1)

def orient (e : Step n) : Stub n 3 × Stub n 3 :=
  if e.1.1 then (e.2.2,e.1.2) else (e.1.2,e.2.2)

def edges : Port n → Arm n → Links n
  | _, [] => []
  | x, (z,b)::a => (x,z)::edges (turn z b) a

def bridge (x y : Port n) (a b : Arm n) : Links n :=
  edges x a ++ (edges y b ++ [(finish turn x a,finish turn y b)])

def path (x y : Port n) (a b : Arm n) := (bridge x y a b).map orient

def across (e : Step n) := e.1.1 ≠ e.2.1

/-- Row simplicity and slot simplicity are explicit. In the last clause
every fresh edge uses a source outside the frozen assignment. -/
structure Legal (F : Prescription n 3) (x y : Port n) (a b : Arm n) : Prop where
  sides : ∀ e ∈ bridge x y a b, across e
  distinct : vertex x ≠ vertex y
  simple : ((a ++ b).map (fun i => vertex i.1)).Nodup
  internal : ∀ e ∈ a ++ b, vertex e.1 ≠ vertex x ∧ vertex e.1 ≠ vertex y ∧
    ∀ f ∈ a ++ b, vertex f.1 = vertex e.1 → f = e
  unique : ((path x y a b).map Prod.fst).Nodup
  fresh : Disjoint (Residual.sources (path x y a b)) (Residual.sources F)

def pins (p : Pairing n 3) (S : EdgeSet n 3) :=
  S.image (fun i => (false,i)) ∪ S.image (fun i => (true,p i))

variable {x y z : Port n} {p : Pairing n 3} {S : EdgeSet n 3}
    {F : Prescription n 3} {a b : Arm n} {e : Step n}

theorem mate_pins (p : Pairing n 3) (S : EdgeSet n 3) (x : Port n) :
    mate p x ∈ pins p S ↔ x ∈ pins p S := by
  rcases x with ⟨_|_,z⟩
  · simp [pins,mate,p.injective.eq_iff]
  · obtain ⟨i,rfl⟩ := p.surjective z
    simp [pins,mate,p.injective.eq_iff]

theorem mate_of_fit (he : across e) (hp : p (orient e).1 = (orient e).2) :
    mate p e.1 = e.2 := by
  rcases e with ⟨⟨_|_,x⟩,⟨_|_,y⟩⟩ <;>
    simp [across,orient,mate] at he hp ⊢
  · exact hp
  · rw [← hp,p.symm_apply_apply]

theorem source_pin (he : across e) (hp : p (orient e).1 = (orient e).2) :
    e.1 ∈ pins p S ↔ (orient e).1 ∈ S := by
  rcases e with ⟨⟨_|_,x⟩,⟨_|_,y⟩⟩ <;>
    simp [across,orient,pins] at he hp ⊢
  subst x
  obtain ⟨i,j⟩ := y
  simp [p.injective.eq_iff]

theorem edge_pin {l : Links n} (hm : e ∈ l) (he : across e)
    (hp : Fits (l.map orient) p) :
    e.1 ∈ pins p (Residual.sources (l.map orient)) ∧
    e.2 ∈ pins p (Residual.sources (l.map orient)) := by
  have hw : orient e ∈ l.map orient := List.mem_map.mpr ⟨e,hm,rfl⟩
  have h0 := hp (orient e) hw
  have h1 := (source_pin he h0).mpr (Residual.mem_sources.mpr ⟨_,hw,rfl⟩)
  exact ⟨h1,by rw [← mate_of_fit he h0,mate_pins]; exact h1⟩

theorem pin_incident {l : Links n} (hs : ∀ e ∈ l, across e) (hp : Fits (l.map orient) p)
    (hz : z ∈ pins p (Residual.sources (l.map orient))) :
    ∃ e ∈ l, z = e.1 ∨ z = e.2 := by
  rcases mem_union.mp hz with h|h <;>
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h <;>
    obtain ⟨r,hr,rfl⟩ := Residual.mem_sources.mp hi <;>
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  · refine ⟨e,he,?_⟩
    have hh := hs e he
    rcases e with ⟨⟨_|_,x⟩,⟨_|_,y⟩⟩ <;> simp [across,orient] at hh ⊢
  · refine ⟨e,he,?_⟩
    rw [hp _ hr]
    have hh := hs e he
    rcases e with ⟨⟨_|_,x⟩,⟨_|_,y⟩⟩ <;> simp [across,orient] at hh ⊢

theorem arm_ports (x : Port n) (a : Arm n) (z : Port n)
    (h : z = finish turn x a ∨ ∃ e ∈ edges x a, z = e.1 ∨ z = e.2) :
    z = x ∨ ∃ e ∈ a, z = e.1 ∨ z = turn e.1 e.2 := by
  induction a generalizing x with
  | nil => simpa [finish,edges] using h
  | cons d a ih =>
    obtain ⟨u,c⟩ := d
    rw [finish,edges] at h
    by_cases hh : z = x ∨ z = u
    · exact hh.elim Or.inl (fun hz => Or.inr ⟨_,List.mem_cons_self ..,Or.inl hz⟩)
    have ht : z = finish turn (turn u c) a ∨
        ∃ e ∈ edges (turn u c) a, z = e.1 ∨ z = e.2 := by
      rcases h with h|⟨e,he,hr⟩
      · exact Or.inl h
      rcases List.mem_cons.mp he with h'|h'
      · subst e; exact (hh hr).elim
      exact Or.inr ⟨e,h',hr⟩
    rcases ih _ ht with h'|⟨e,he,hr⟩
    · exact Or.inr ⟨_,List.mem_cons_self ..,Or.inr h'⟩
    · exact Or.inr ⟨e,List.mem_cons_of_mem _ he,hr⟩

abbrev Duo (n : ℕ) := Arm n × Arm n

def scripts (n u v : ℕ) := plans (Port n) u ×ˢ plans (Port n) v

def family (F : Prescription n 3) (W : Finset (Bool × Fin n)) (x y : Port n) (u v : ℕ) :=
  (scripts n u v).filter fun i => Legal F x y i.1 i.2 ∧
    ∀ j ∈ i.1 ++ i.2, vertex j.1 ∉ W

def code (x y : Port n) (i : Duo n) := path x y i.1 i.2

def mass (D : Port n → Law (Port n)) (x y : Port n) (i : Duo n) :=
  wt turn D x i.1 * wt turn D y i.2

theorem length_pair {i : Duo n} (h : i ∈ scripts n u v) : i.1.length = u ∧ i.2.length = v :=
  ⟨mem_plans.mp (mem_product.mp h).1,mem_plans.mp (mem_product.mp h).2⟩

def twoWords (B : Mask n d) (F : Prescription n 3) (W : Finset (Bool × Fin n))
    (x y : Port n) (u v : ℕ) :=
  ∑ i ∈ family F W x y u v, ∑ j ∈ family F W x y u v,
    Residual.price B.left B.right F (code x y i ++ code x y j)

def oneWord (B : Mask n d) (F : Prescription n 3) (W : Finset (Bool × Fin n))
    (x y : Port n) (u v : ℕ) :=
  ∑ i ∈ family F W x y u v, Residual.price B.left B.right F (code x y i)

def used (p : Pairing n 3) (x y : Port n) (a b : Arm n) :=
  pins p (Residual.sources (path x y a b))

theorem unused_exit (hl : Legal F x y a b) (hp : Fits (path x y a b) p)
    (i : Port n × Bool) (hi : i ∈ a ++ b) : turn i.1 (!i.2) ∉ used p x y a b := by
  let z := turn i.1 (!i.2)
  obtain ⟨hx,hy,hf⟩ := hl.internal i hi
  have hvi : vertex i.1 = vertex z := rfl
  have hleft : z ≠ x := fun h => hx (hvi.trans (congrArg vertex h))
  have hright : z ≠ y := fun h => hy (hvi.trans (congrArg vertex h))
  have hn (j : Port n × Bool) (hj : j ∈ a ++ b)
      (h : z = j.1 ∨ z = turn j.1 j.2) : False := by
    have hv : vertex j.1 = vertex i.1 := by
      rcases h with h|h <;> exact (congrArg vertex h).symm
    rw [hf j hj hv] at h
    exact h.elim (exits i.1 (!i.2)).1 (exits i.1 i.2).2
  have h0 (h : z = finish turn x a ∨ ∃ e ∈ edges x a, z = e.1 ∨ z = e.2) : False := by
    rcases arm_ports _ _ _ h with he|⟨j,hj,he⟩
    · exact hleft he
    exact hn j (List.mem_append.mpr (Or.inl hj)) he
  have h1 (h : z = finish turn y b ∨ ∃ e ∈ edges y b, z = e.1 ∨ z = e.2) : False := by
    rcases arm_ports _ _ _ h with he|⟨j,hj,he⟩
    · exact hright he
    exact hn j (List.mem_append.mpr (Or.inr hj)) he
  intro hz
  obtain ⟨e,he,hr⟩ := pin_incident hl.sides hp hz
  rcases List.mem_append.mp he with hh|hh
  · exact h0 (.inr ⟨e,hh,hr⟩)
  rcases List.mem_append.mp hh with hh'|hh'
  · exact h1 (.inr ⟨e,hh',hr⟩)
  rw [List.mem_singleton.mp hh'] at hr
  exact hr.elim (fun h => h0 (.inl h)) (fun h => h1 (.inl h))

theorem align_arm (A : Finset (Port n)) (p : Pairing n 3) (x : Port n) (a : Arm n)
    (hm : ∀ e ∈ edges x a, e.1 ∈ A ∧ mate p e.1 = e.2)
    (ht : finish turn x a ∈ A)
    (hu : ∀ i ∈ a, turn i.1 (!i.2) ∉ A) :
    Aligned turn A (mate p) x a := by
  induction a generalizing x with
  | nil => exact ht
  | cons i a ih =>
    obtain ⟨z,c⟩ := i
    rw [edges] at hm
    obtain ⟨h,h'⟩ := hm _ (List.mem_cons_self ..)
    rw [Aligned]
    exact ⟨h,h',hu _ (List.mem_cons_self ..),
      ih _ (fun _ he => hm _ (List.mem_cons_of_mem _ he)) ht
        (fun _ he => hu _ (List.mem_cons_of_mem _ he))⟩

theorem physical_prefix (hl : Legal F x y a b) (hp : Fits (path x y a b) p) :
    Aligned turn (used p x y a b) (mate p) x a ∧
    Aligned turn (used p x y a b) (mate p) y b := by
  have h (e) (he : e ∈ bridge x y a b) : e.1 ∈ used p x y a b ∧ mate p e.1 = e.2 :=
    ⟨(edge_pin he (hl.sides e he) hp).1,mate_of_fit (hl.sides e he)
      (hp _ (List.mem_map.mpr ⟨e,he,rfl⟩))⟩
  have he : (finish turn x a,finish turn y b) ∈ bridge x y a b := by simp [bridge]
  obtain ⟨hx,hy⟩ := edge_pin he (hl.sides _ he) hp
  exact ⟨align_arm _ _ _ _ (fun e h' => h e (List.mem_append.mpr (.inl h'))) hx
           (fun i h' => unused_exit hl hp i (List.mem_append.mpr (.inl h'))),
         align_arm _ _ _ _ (fun e h' => h e (List.mem_append.mpr
           (.inr (List.mem_append.mpr (.inl h'))))) hy
           (fun i h' => unused_exit hl hp i (List.mem_append.mpr (.inr h')))⟩

end Route
end Virial.RandomMatching.Connected
