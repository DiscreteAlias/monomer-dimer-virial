import Virial.RandomConnectedTrace
import Virial.RandomConnectedPhysicalRate

/-!
# Physical path count as a binary traversal in the realized pairing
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

variable {p : Pairing n 3} {u v : ℕ}

def bits (u : ℕ) := (plans Unit u).image (List.map Prod.snd)

theorem mem_bits {r : List Bool} : r ∈ bits u ↔ r.length = u := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    rw [List.length_map,mem_plans.mp ha]
  intro h
  refine mem_image.mpr ⟨r.map (fun b => ((),b)),mem_plans.mpr ?_,?_⟩
  · simpa using h
  simp [Function.comp_def]

def readings (p : Pairing n 3) (U : Rows n) (x y : Port n) (u v : ℕ) :=
  ((bits u) ×ˢ (bits v)).filter fun e => connects p U x y (traceArm p x e.1) (traceArm p y e.2)

def seen (F : Prescription n 3) (U : Rows n) (x y : Port n) (u v : ℕ) (p : Pairing n 3) :=
  (family F U x y u v).filter fun i => Fits (code x y i) p

theorem seen_count (F : Prescription n 3) (U : Rows n) (x y : Port n) (u v : ℕ)
    (p : Pairing n 3) : (seen F U x y u v p).card = count F U x y u v p := by
  have hh := unroll F U x y u v p
  have he : (count F U x y u v p : ℝ) = ((seen F U x y u v p).card:ℝ) := by
    simpa [seen,present,← sum_filter] using hh
  exact (Nat.cast_injective (R := ℝ) he).symm

def readBits (i : Duo n) := (i.1.map Prod.snd,i.2.map Prod.snd)

def rebuild (p : Pairing n 3) (x y : Port n) (i : List Bool × List Bool) :=
  (traceArm p x i.1,traceArm p y i.2)

theorem rebuild_bits (p : Pairing n 3) (x y : Port n) (i : List Bool × List Bool) :
    readBits (rebuild p x y i) = i := by simp [readBits,rebuild,trace_bits]

theorem read_seen {i : Duo n} (hi : i ∈ seen F U x y u v p) :
    rebuild p x y (readBits i) = i ∧ readBits i ∈ readings p U x y u v := by
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  obtain ⟨hi,hl,ho⟩ := mem_filter.mp hi
  obtain ⟨hu,hv⟩ := length_pair hi
  have he (e) (hm : e ∈ bridge x y i.1 i.2) : mate p e.1 = e.2 :=
    mate_of_fit (hl.sides _ hm) (hp _ (List.mem_map.mpr ⟨_,hm,rfl⟩))
  have hx : traceArm p x (i.1.map Prod.snd) = i.1 :=
    recover fun e hm => he e (List.mem_append.mpr (.inl hm))
  have hy : traceArm p y (i.2.map Prod.snd) = i.2 :=
    recover fun e hm => he e (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hm))))
  refine ⟨Prod.ext hx hy,mem_filter.mpr ⟨mem_product.mpr ⟨mem_bits.mpr ?_,mem_bits.mpr ?_⟩,?_⟩⟩
  · simp [readBits,hu]
  · simp [readBits,hv]
  dsimp only [readBits]
  rw [hx,hy]
  exact ⟨avoids_of_simple hl.simple ho,
    he (finish turn x i.1,finish turn y i.2) (by simp [bridge])⟩


theorem build_seen (h : Room B F U x y) {i : List Bool × List Bool}
    (hi : i ∈ readings p U x y u v) : rebuild p x y i ∈ seen F U x y u v p := by
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  obtain ⟨hu,hv⟩ := mem_product.mp hi
  obtain ⟨hl,hp⟩ := trace_legal h p i.1 i.2 hc
  have len (x : Port n) (r : List Bool) : (traceArm p x r).length = r.length := by
    simpa only [List.length_map] using congrArg List.length (trace_bits p x r)
  have hs : rebuild p x y i ∈ scripts n u v :=
    mem_product.mpr ⟨mem_plans.mpr ((len x _).trans (mem_bits.mp hu)),
      mem_plans.mpr ((len y _).trans (mem_bits.mp hv))⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs,hl,outside_rows hc.1⟩,hp⟩

theorem binary_count (h : Room B F U x y) (p : Pairing n 3) (u v : ℕ) :
    (readings p U x y u v).card = count F U x y u v p := by
  rw [← seen_count]
  refine card_bij (fun i _ => rebuild p x y i) (fun _ hi => build_seen h hi) ?_ ?_
  · intro i hi j hj he
    simpa only [rebuild_bits] using congrArg readBits he
  intro i hi
  exact ⟨readBits i,(read_seen hi).2,(read_seen hi).1⟩

variable {l k : ℕ} {P : Law (Pairing n 3)} {A w t M D J : ℝ}

theorem binary_rate (hA : 0 ≤ A) (hn : 0 < n)
    (hw : ∀ p, P.mass p = if ∀ i, B.right (p i) = B.left i then w else 0)
    (hl : Noise.large B.right A) (hk : (Residual.sources F).card + 2*(u+v+1) ≤ k)
    (ha : A*k ≤ (n:ℝ)) (hf : k*(A/n*k) ≤ (1:ℝ)/2)
    (hp : 0 < prob P F) (hu : (2:ℝ)^u ≤ n) (hv : (2:ℝ)^v ≤ n)
    (hr : Room B F U x y) (hs : side x.1 u ≠ side y.1 v)
    (ht : 0 ≤ t) (hD : M^2 ≤ D) (hg : D + M^2 ≤ 2*D*t^2)
    (hm : ∀ i, Fork.Mixed (kernel turn (draw B)) (feature B i) t M l)
    (hu' : u ≤ l) (hv' : v ≤ l) (hj : (2*t^2)^(u+v) ≤ J*n) :
    refreshed P F (fun p => (((readings p U x y u v).card:ℝ) - center n u v)^2) ≤
      2^(u+v)/(n:ℝ) * rateConstant u v k d A (rowCost U u v A) D J := by
  simpa only [binary_count hr] using
    (physical_rate hA hn hw hl hk ha hf hp hu hv hr hs ht hD hg hm hu' hv' hj)


end Route
end Virial.RandomMatching.Connected

