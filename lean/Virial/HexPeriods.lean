import Virial.HexSpace

/-!
# Physical periods of the six-dimensional Eisenstein construction

The integer decoder is a left inverse on the period subgroup. On multiples
of nine it is also a right inverse, so the real span of the shifts contains
every embedded integer vector. Integrality of the squared energy separates
distinct shifts.
-/

noncomputable section

namespace Virial.Hex

theorem decode_shift (z : Triple) : decode (shift z) = z := by
  ext <;>
    simp [decode, unLattice, unPi, third, shift, stretch, lattice, piMul] <;>
    (try simp only [nsmul_eq_mul, Nat.cast_ofNat]) <;> omega

theorem shift_injective : Function.Injective shift :=
  Function.LeftInverse.injective decode_shift

private theorem shift_nine (z : Triple) : shift (decode ((9 : ℕ) • z)) = (9 : ℕ) • z := by
  ext <;>
    simp [decode, unLattice, unPi, third, shift, stretch, lattice, piMul] <;>
    (try simp only [nsmul_eq_mul, Nat.cast_ofNat]) <;> omega

/-- The physical translation vectors span all six real dimensions. -/
theorem full_rank :
    Submodule.span ℝ (Set.range (fun z => embed (shift z))) = ⊤ := by
  let S := Submodule.span ℝ (Set.range (fun z => embed (shift z)))
  apply top_unique
  rw [← span_embed]
  apply Submodule.span_le.mpr
  rintro _ ⟨z, rfl⟩
  change embed z ∈ S
  have h : IsUnit (9 : ℝ) := isUnit_iff_ne_zero.mpr (by norm_num)
  apply (S.smul_mem_iff_of_isUnit h).mp
  rw [ofNat_smul_eq_nsmul, ← map_nsmul, ← shift_nine]
  exact Submodule.subset_span ⟨decode ((9 : ℕ) • z), rfl⟩

/-- Distinct period indices give shifts separated by a uniform positive distance. -/
theorem shift_discrete (z : Triple) (h : z ≠ 0) : 1 / 2 ≤ ‖embed (shift z)‖ ^ 2 := by
  have hs : embed (shift z) ≠ 0 := by
    intro e
    apply h
    apply shift_injective
    apply injective_embed
    rw [map_zero, map_zero, e]
  have hd : ‖embed (shift z)‖ ^ 2 = (energy (shift z) : ℝ) / 2 := by
    simpa only [map_zero, dist_zero_right, sub_zero] using dist_sq (shift z) 0
  have hp : (0 : ℝ) < energy (shift z) := by
    linarith only [hd, pow_pos (norm_pos_iff.mpr hs) 2]
  have hi : 0 < energy (shift z) := by exact_mod_cast hp
  have hi' : 1 ≤ energy (shift z) := by omega
  have hr : (1 : ℝ) ≤ energy (shift z) := by exact_mod_cast hi'
  linarith only [hd, hr]

end Virial.Hex
