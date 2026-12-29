import Virial.RandomBicycleExpansion

/-!
# The signed path sum equals a sum of reciprocal cycle coefficients

This is an identity for each fixed choice of attachment marks, before
any growth estimate. A missing path has unit mass at length zero.
-/
noncomputable section
open Finset
open PowerSeries (X)
namespace Virial.RandomMatching.Bicycle

variable {r B : ℝ} {K L : ℕ → ℝ} {F : Completion r B}

def noPath (q : ℕ) : ℝ := if q = 0 then 1 else 0

theorem noPath_series (a : ℕ) : stretch noPath a = 1 := by
  ext n
  simp only [stretch,PowerSeries.coeff_mk,noPath,PowerSeries.coeff_one]
  by_cases hz : n = 0
  · simp [hz]
  rw [if_neg hz]
  split
  · next hd =>
    have hn : n/(a+1) ≠ 0 := by
      intro h
      have he := Nat.mul_div_cancel' hd
      rw [h,mul_zero] at he
      exact hz he.symm
    rw [if_neg hn]
  · rfl

structure Realizes (F : Completion r B) (K L : ℕ → ℝ) : Prop where
  left : ∀ a, (F.left a).series = stretch K a
  right : ∀ a, (F.right a).series = stretch L a
  positive : ∀ p q, K p ≠ 0 → L q ≠ 0 →
    0 < F.routes.x.length p q ∧ 0 < F.routes.y.length p q ∧
    (F.includeThird = true → 0 < F.routes.z.length p q)

theorem Route.positive (v : Route) {p q : ℕ} (hp : 0 < p)
    (hq : 0 < q ∨ v.second = 0) : 0 < v.length p q := by
  have h1 := Nat.mul_le_mul_left v.first hp
  have h2 : v.second ≤ v.second*q := by
    rcases hq with h|h
    · simpa using Nat.mul_le_mul_left v.second h
    · simp [h]
  have h3 := v.pays
  unfold length
  omega

theorem realizes_two (hr : 6 ≤ r) (hk : PathBound r B K) (hl : PathBound r B L)
    (v : Routes) (b : Bool) : Realizes (Completion.two hr hk hl v b) K L := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_⟩
  intro p q h1 h2
  have hp : 0 < p := Nat.pos_of_ne_zero fun h => h1 (h ▸ hk.zero)
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => h2 (h ▸ hl.zero)
  exact ⟨v.x.positive hp (.inl hq),v.y.positive hp (.inl hq),fun _ => v.z.positive hp (.inl hq)⟩

theorem realizes_one (hr : 6 ≤ r) (hb : 1 ≤ B) (hk : PathBound r B K)
    (v : Routes) (ha : v.x.second = 0 ∧ v.y.second = 0 ∧ v.z.second = 0) (b : Bool) :
    Realizes (Completion.one hr hb hk v ha b) K noPath := by
  refine ⟨fun _ => rfl,fun a => (noPath_series a).symm,?_⟩
  intro p q h1 _
  have hp : 0 < p := Nat.pos_of_ne_zero fun h => h1 (h ▸ hk.zero)
  exact ⟨v.x.positive hp (.inr ha.1),v.y.positive hp (.inr ha.2.1),
    fun _ => v.z.positive hp (.inr ha.2.2)⟩

theorem piece_expansion (hF : Realizes F K L) (t h i j k : ℕ) :
    F.piece t h i j k = ∑ p ∈ range (t+1), ∑ q ∈ range (t+1),
      K p * L q * placed t h F.routes i j k p q := by
  let v := F.routes
  let c := h + v.uses Route.fixed i j k
  let a := v.uses Route.first i j k
  let b := v.uses Route.second i j k
  rw [Completion.piece,contribution,hF.left,hF.right]
  change (-1:ℝ)^(i+j+k) * term t (X^c * (diff^3 * (stretch K a * stretch L b))) = _
  rw [show X^c * (diff^3 * (stretch K a * stretch L b)) =
      diff^3 * X^c * stretch L b * stretch K a by ring,extract_path,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_right_comm _ (stretch L b),extract_path,mul_sum,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  have he : diff^3 * X^c * X^((a+1)*p) * X^((b+1)*q) =
      diff^3 * X^(h+p+q) * X^(i*v.x.length p q+j*v.y.length p q+k*v.z.length p q) := by
    rw [mul_assoc,mul_assoc,← pow_add,← pow_add,mul_assoc,← pow_add,
      ← Nat.add_assoc,variable_exponents v]
  rw [he,placed]
  unfold v
  ring

private theorem shuffle (t m : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ i ∈ range (t+1), ∑ j ∈ range (t+1), ∑ k ∈ range m,
       ∑ p ∈ range (t+1), ∑ q ∈ range (t+1), f i j k p q) =
    ∑ p ∈ range (t+1), ∑ q ∈ range (t+1),
       ∑ i ∈ range (t+1), ∑ j ∈ range (t+1), ∑ k ∈ range m, f i j k p q := by
  let I := range (t+1)
  let J := range m
  have step (g : ℕ → ℕ → ℕ → ℕ → ℝ) :
      (∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ J, ∑ p ∈ I, g i j k p) =
      ∑ p ∈ I, ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ J, g i j k p := by
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  rw [step (fun i j k p => ∑ q ∈ I, f i j k p q)]
  exact sum_congr rfl fun p _ => step (fun i j k q => f i j k p q)

theorem completion_identity (hF : Realizes F K L) (t h : ℕ) :
    F.total t h = ∑ p ∈ range (t+1), ∑ q ∈ range (t+1),
      K p * L q * blockWeight t h F.routes F.includeThird p q := by
  unfold Completion.total
  simp_rw [piece_expansion hF]
  rw [shuffle]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases hp : K p = 0
  · simp [hp]
  by_cases hq : L q = 0
  · simp [hq]
  obtain ⟨hx,hy,hz⟩ := hF.positive p q hp hq
  rw [blockWeight,block_expansion _ _ _ _ _ _ hx hy hz]
  simp only [mul_sum,placed]

end Virial.RandomMatching.Bicycle
