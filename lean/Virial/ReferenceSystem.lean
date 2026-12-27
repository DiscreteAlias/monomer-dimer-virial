import Virial.ForwardDisk
import Virial.ReturnBlock

/-! Species 0 is the full root, 1 the bridge, and j+1 the internal
ratio of depth j. The final multiplicity is zero. -/
namespace Virial.Grid
open FirstReturn

abbrev Species (n : ℕ) := Fin (2*n+1)

def idx (n j : ℕ) : Species n := ⟨j % (2*n+1), Nat.mod_lt _ (by omega)⟩

def family (n : ℕ) (i : Species n) : List (Species n) :=
  if i.val = 0 then idx n 1 :: List.replicate n (idx n 2)
  else if i.val = 1 then List.replicate n (idx n 2)
  else idx n 1 :: List.replicate (n - i.val/2) (idx n (i.val+1))

noncomputable def build (n : ℕ) (z : ℂ) (x : Species n → ℂ) (trial : Model) : Model :=
  ⟨z, x (idx n 0), x (idx n 1), fun j => x (idx n (j+1)), trial.α, trial.β, trial.split⟩

theorem idx_val {n j : ℕ} (hj : j ≤ 2*n) : (idx n j).val = j :=
  Nat.mod_eq_of_lt (by omega)

theorem reference {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : 0 < z.im)
    {x : Species n → ℂ} (hx : Forward.Lower x)
    (eqn : Forward.next (family n) (fun _ => z) x = x) (trial : Model) :
    Reference (build n z x trial) n := by
  have hh (i : Species n) : z * x i = 1 + x i * ((family n i).map x).sum := by
    have he : (z - ((family n i).map x).sum)⁻¹ = x i := congrFun eqn i
    have hp := hz.trans_le (Forward.denom_im (fun j => (hx j).le) z (family n i))
    have h : (z - ((family n i).map x).sum) * x i = 1 := by
      exact (congrArg ((z - ((family n i).map x).sum) * ·) he.symm).trans
        (mul_inv_cancel₀ (Forward.upper_ne hp))
    linear_combination h
  have h0 := hh (idx n 0)
  have h1 := hh (idx n 1)
  simp only [family, idx_val (n:=n) (j:=0) (by omega), idx_val (n:=n) (j:=1) (by omega),
    if_true, one_ne_zero, if_false, List.map_cons, List.map_replicate, List.sum_cons,
    List.sum_replicate, nsmul_eq_mul] at h0 h1
  constructor
  · change z * x (idx n 0) = _
    rw [h0]
    simp only [build]
    ring
  · change z * x (idx n 1) = _
    rw [h1]
    simp only [build]
    ring
  intro j hj
  have hs := hh (idx n (j+2))
  simp only [family, idx_val (n:=n) (j:=j+2) (by omega),
    if_neg (show j+2 ≠ 0 by omega), if_neg (show j+2 ≠ 1 by omega),
    List.map_cons, List.map_replicate, List.sum_cons, List.sum_replicate, nsmul_eq_mul] at hs
  change z * x (idx n (j+2)) = _
  rw [hs]
  simp only [build]
  ring

end Virial.Grid
