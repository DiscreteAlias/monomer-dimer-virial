import Virial.ParameterMidpoint
import Virial.SampleCode

/-! Exact covering test on a common dyadic mesh of 32768 intervals
per piece. The last mesh cell includes the endpoint t = 1. -/
namespace Virial.Grid

def mesh : ℕ := 32768
theorem mesh_pos : 0 < mesh := by decide

structure Tile where
  side : ℕ
  lo : ℕ
  hi : ℕ

def tile (a : ℕ) : Tile :=
  let address := column a 0
  let side := address / 10^10
  let m := address / 10^5 % 10^5
  let i := address % 10^5
  ⟨side, i*(mesh/m), (i+1)*(mesh/m)⟩

def Tile.first (t : Tile) := t.side*mesh+t.lo
def Tile.last (t : Tile) := t.side*mesh+t.hi

def Tile.fits (t : Tile) (s : Curve) (p : Box) : Bool :=
  decide (t.lo < t.hi ∧ t.hi ≤ mesh ∧
    s.speed * (t.hi-t.lo) + 2*(2*mesh) ≤ p.r*(2*mesh)) &&
  s.centered p.p (direction s.circular (t.lo+t.hi) (2*mesh))

private theorem middle_bound {a b : ℕ} {u : ℝ} (h : a ≤ b)
    (ha : a ≤ u*mesh) (hb : u*mesh ≤ b) :
    |u - (↑(a+b : ℕ) / ↑(2*mesh : ℕ) : ℝ)| ≤ ↑(b-a : ℕ) / (↑(2*mesh : ℕ):ℝ) := by
  have hp : (0:ℝ) < ↑(2*mesh : ℕ) := by exact_mod_cast Nat.mul_pos (by decide) mesh_pos
  rw [Nat.cast_sub h, Nat.cast_add, abs_le, ← neg_div,
    div_le_iff₀ hp, le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  push_cast
  constructor <;> linarith

theorem Tile.encloses {t : Tile} {s : Curve} {p : Box} {u : ℝ} (h : t.fits s p = true)
    (ha : t.lo ≤ u*mesh) (hb : u*mesh ≤ t.hi) : p.has (s.atTime u) := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl,_,hk⟩,hc⟩ := h
  have hm := middle_bound hl.le ha hb
  have ht : 0 < 2*mesh := Nat.mul_pos (by decide) mesh_pos
  have hp : (0:ℝ) < ↑(2*mesh : ℕ) := by exact_mod_cast ht
  let v : ℝ := ↑(t.lo+t.hi : ℕ) / ↑(2*mesh : ℕ)
  have hd := s.midpoint p.p _ _ ht hc
  have he := (s.lipschitz u v).trans (mul_le_mul_of_nonneg_left hm (nn _))
  have hr : val s.speed * (↑(t.hi-t.lo : ℕ) / (↑(2*mesh : ℕ):ℝ)) + val 2 ≤ val p.r := by
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hp.ne']
    have hq := scale_pos
    unfold val
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right hq]
    exact_mod_cast hk
  have hh := norm_add_le (s.atTime u - s.atTime v) (s.atTime v - p.p.center)
  rw [sub_add_sub_cancel] at hh
  exact hh.trans ((add_le_add he hd).trans hr)

def chain (n : ℕ) (C : ℕ → Curve) : ℕ → List ℕ → Bool
  | fromTick, [] => decide (fromTick = 5*mesh)
  | fromTick, a::l =>
    let t := tile a
    decide (t.first = fromTick) && t.fits (C t.side) (decode n a).domain &&
      chain n C t.last l

theorem locate {n : ℕ} {C : ℕ → Curve} {l : List ℕ} {k q : ℕ}
    (hc : chain n C k l = true) (lo : k ≤ q) (hi : q < 5*mesh) :
    ∃ a ∈ l, (tile a).first ≤ q ∧ q < (tile a).last ∧
      (tile a).fits (C (tile a).side) (decode n a).domain = true := by
  induction l generalizing k with
  | nil => simp only [chain, decide_eq_true_eq] at hc; omega
  | cons a l ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases h : q < (tile a).last
    · exact ⟨a,by simp, hc.1.1.le.trans lo,h,hc.1.2⟩
    obtain ⟨b,hb,ht⟩ := ih hc.2 (le_of_not_gt h)
    exact ⟨b,List.mem_cons_of_mem _ hb,ht⟩

/-- Retain the tick interval so branch choices can depend on the position in a piece. -/
theorem covers_interval {n : ℕ} {C : ℕ → Curve} {l : List ℕ} (hc : chain n C 0 l = true)
    {j : ℕ} (hj : j < 5) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ∃ a ∈ l, (tile a).side = j ∧ (tile a).lo ≤ u*mesh ∧
      u*mesh ≤ (tile a).hi ∧ (decode n a).domain.has ((C j).atTime u) := by
  let r := min ⌊u*mesh⌋₊ (mesh-1)
  have hr : r < mesh := by unfold r mesh; omega
  obtain ⟨a,ha,hl,hh,hf⟩ := locate hc (Nat.zero_le (j*mesh+r))
    (by unfold mesh at *; omega)
  have ht := hf
  simp only [Tile.fits, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨h₁,h₂,_⟩,_⟩ := ht
  simp only [Tile.first, Tile.last] at hl hh
  have he : (tile a).side = j := by unfold mesh at *; omega
  rw [he] at hl hh hf
  have hv : (0:ℝ) ≤ u*mesh := mul_nonneg hu.1 (Nat.cast_nonneg _)
  suffices (tile a).lo ≤ u*mesh ∧ u*mesh ≤ (tile a).hi from
    ⟨a,ha,he,this.1,this.2,Tile.encloses hf this.1 this.2⟩
  constructor
  · have hl' : (tile a).lo ≤ ⌊u*mesh⌋₊ := by unfold r at hl; omega
    exact (Nat.le_floor_iff hv).mp hl'
  by_cases h : (tile a).hi = mesh
  · rw [h]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hu.2
  have hh' : ⌊u*mesh⌋₊ < (tile a).hi := by unfold r at hh; omega
  exact ((Nat.floor_lt hv).mp hh').le

theorem covers_piece {n : ℕ} {C : ℕ → Curve} {l : List ℕ} (hc : chain n C 0 l = true)
    {j : ℕ} (hj : j < 5) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ∃ a ∈ l, (tile a).side = j ∧ (decode n a).domain.has ((C j).atTime u) := by
  obtain ⟨a,ha,he,_,_,hz⟩ := covers_interval hc hj hu
  exact ⟨a,ha,he,hz⟩

theorem covers {n : ℕ} {C : ℕ → Curve} {l : List ℕ} (hc : chain n C 0 l = true)
    {j : ℕ} (hj : j < 5) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ∃ a ∈ l, (decode n a).domain.has ((C j).atTime u) := by
  obtain ⟨a,ha,_,hz⟩ := covers_piece hc hj hu
  exact ⟨a,ha,hz⟩

end Virial.Grid
