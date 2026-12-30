import Virial.RandomConnectedAcceptance
import Virial.RandomConnectedDecode

/-!
# Realized paths read directly from a pairing and two lists of bits
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing

namespace Route
variable {X : Type} [Fintype X]

open Residual
variable {n d : ℕ} {x y z : Port n} {B : Mask n d} {U : Rows n}
    {F : Prescription n 3} {a b : Arm n}

variable {p : Pairing n 3}

/-- No weights or masks are used when tracing an actual pairing. -/
def traceArm (p : Pairing n 3) : Port n → List Bool → Arm n
  | _, [] => []
  | x, c::r => (mate p x,c)::traceArm p (turn (mate p x) c) r

theorem trace_bits (p : Pairing n 3) (x : Port n) (r : List Bool) :
    (traceArm p x r).map Prod.snd = r := by
  induction r generalizing x with
  | nil => rfl
  | cons c r ih => simp [traceArm,ih]

theorem recover (h : ∀ e ∈ edges x a, mate p e.1 = e.2) :
    traceArm p x (a.map Prod.snd) = a := by
  induction a generalizing x with
  | nil => rfl
  | cons j a ih =>
    obtain ⟨z,c⟩ := j
    rw [edges] at h
    have hh : mate p x = z := h _ (List.mem_cons_self ..)
    rw [List.map_cons,traceArm,hh]
    exact congrArg (List.cons (z,c)) (ih fun e he => h e (List.mem_cons_of_mem _ he))

theorem trace_follows (p : Pairing n 3) (x : Port n) (r : List Bool) :
    ∀ e ∈ edges x (traceArm p x r), mate p e.1 = e.2 := by
  induction r generalizing x with
  | nil => simp [traceArm,edges]
  | cons c r ih =>
    rw [traceArm,edges]
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · rfl
    exact ih _ e he

theorem mate_fits (hm : mate p x = z) : p (orient (x,z)).1 = (orient (x,z)).2 := by
  subst z
  rcases x with ⟨_|_,s⟩ <;> simp [mate,orient]

theorem mate_data (ht : ∀ i, B.right (p i) = B.left i) (x : Port n) :
    across (x,mate p x) ∧ shade B (mate p x) = shade B x ∧ (draw B x).mass (mate p x) ≠ 0 := by
  let C : Mask n d := ⟨B.left,B.right,p,ht⟩
  have hh : mate p x ∈ pool B x := pool_mem C x
  have hp := (mem_filter.mp hh).2
  have hc : 0 < ((pool B x).card : ℝ) := by exact_mod_cast card_pos.mpr ⟨_,hh⟩
  refine ⟨hp.1.symm,hp.2,?_⟩
  simp only [draw,Noise.uniform,if_pos hh]
  exact inv_ne_zero hc.ne'

theorem trace_weight (ht : ∀ i, B.right (p i) = B.left i) (x : Port n) (r : List Bool) :
    wt turn (draw B) x (traceArm p x r) ≠ 0 := by
  induction r generalizing x with
  | nil => simp [traceArm,wt]
  | cons c r ih =>
    rw [traceArm,wt]
    exact mul_ne_zero (div_ne_zero (mate_data ht x).2.2 (by norm_num)) (ih _)

/-- The only tests on the realized trajectory are simplicity, exclusion
of the marked rows and an actual matching edge joining the tips. -/
def connects (p : Pairing n 3) (U : Rows n) (x y : Port n) (a b : Arm n) :=
  avoids U (a++b) ∧ mate p (finish turn x a) = finish turn y b

theorem avoids_of_simple (hs : ((a.map (fun i => vertex i.1))).Nodup)
    (ho : ∀ i ∈ a, vertex i.1 ∉ U) : avoids U a := by
  induction a generalizing U with
  | nil => simp [avoids]
  | cons j a ih =>
    obtain ⟨z,c⟩ := j
    rw [List.map_cons,List.nodup_cons] at hs
    rw [avoids]
    refine ⟨ho _ (List.mem_cons_self ..),ih hs.2 ?_⟩
    intro i hi he
    rcases mem_insert.mp he with he|he
    · exact hs.1 (List.mem_map.mpr ⟨i,hi,he⟩)
    exact ho _ (List.mem_cons_of_mem _ hi) he


theorem trace_legal (h : Room B F U x y) (p : Pairing n 3) (r s : List Bool)
    (hc : connects p U x y (traceArm p x r) (traceArm p y s)) :
    Legal F x y (traceArm p x r) (traceArm p y s) ∧
    Fits (path x y (traceArm p x r) (traceArm p y s)) p := by
  let C : Mask n 1 := ⟨fun _ => 0,fun _ => 0,p,fun _ => rfl⟩
  have hr : Room C F U x y := by
    obtain ⟨q,_,hq⟩ := h.fit
    exact ⟨⟨q,fun _ => rfl,hq⟩,h.covered,h.left,h.right,h.apart,h.start,h.stop⟩
  have ht : ∀ i, C.right (p i) = C.left i := fun _ => rfl
  have hh := mate_data (B := C) (p := p) ht (finish turn x (traceArm p x r))
  rw [hc.2] at hh
  have hx := both_arms hr hc.1 (trace_weight (B := C) (p := p) ht x r) (trace_weight (B := C) (p := p) ht y s) hh.1 hh.2.1
  refine ⟨⟨hx.sides,h.apart,simple_rows hc.1,?_,hx.unique,hx.fresh⟩,?_⟩
  · intro j hj
    have he := outside_rows hc.1 j hj
    exact ⟨fun eq => he (eq.symm ▸ h.left),fun eq => he (eq.symm ▸ h.right),exclusive hc.1 j hj⟩
  intro e he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  refine mate_fits (x := j.1) (z := j.2) ?_
  rcases List.mem_append.mp hj with hj|hj
  · exact trace_follows p x r _ hj
  rcases List.mem_append.mp hj with hj|hj
  · exact trace_follows p y s _ hj
  rw [List.mem_singleton.mp hj]
  exact hc.2


end Route
end Virial.RandomMatching.Connected

