import Virial.CostLocal
import Virial.ReturnCosts

/-! Ordinary departures, the two immediate-root exceptions, and the
coarse case with its zero trial on a vertical segment. -/
namespace Virial.Grid
open FirstReturn

theorem max_val (a b : ℕ) : val (max a b) = max (val a) (val b) :=
  (Certificate.Fixed.max_scale a b Q Q_pos).symm

variable {z h : Box} {M : Model} {t : Trial}

theorem Data.joint_ok (d : Data z h t M) (n m : ℕ) :
    size (missing M.z M.h) ≤ val (joint z h t n m) ∧
    ∀ k ≤ m, size (present M.z M.h M.α M.β k n) ≤ val (joint z h t n m) := by
  induction m with
  | zero =>
    rw [joint, max_val]
    refine ⟨le_max_of_le_left d.absent_ok.size_le, fun k hk => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact le_max_of_le_right (d.local_ok 0 n).size_le
  | succ m ih =>
    rw [joint, max_val]
    refine ⟨le_max_of_le_left ih.1, fun k hk => ?_⟩
    rcases Nat.eq_or_lt_of_le hk with rfl|hl
    · exact le_max_of_le_right (d.local_ok _ n).size_le
    exact le_max_of_le_left (ih.2 k (by omega))

theorem Data.sharp_ok (d : Data z h rectTrial M) (hs : M.split = true) :
    Sharp M (val (exceptional z h).c) (val (usual z h).v) (val (exceptional z h).v) := by
  have hom : M.ordinary mass ≤ val (usual z h).v := by
    simp only [Model.ordinary, Model.miss, Model.cost, Model.round, hs, if_true,
      usual, Cost.join, max_val, mass]
    exact max_le (le_max_of_le_left (nn _)) (max_le_max d.absent_ok.2
      (max_le_max (d.local_ok 0 2).2 (max_le_max (d.local_ok 1 2).2 (d.local_ok 2 2).2)))
  have hop : M.ordinary phase ≤ val (usual z h).c := by
    simp only [Model.ordinary, Model.miss, Model.cost, Model.round, hs, if_true,
      usual, Cost.join, max_val, phase]
    exact max_le (le_max_of_le_left (nn _)) (max_le_max d.absent_ok.1
      (max_le_max (d.local_ok 0 2).1 (max_le_max (d.local_ok 1 2).1 (d.local_ok 2 2).1)))
  have ham : M.allMax mass ≤ val (exceptional z h).v := by
    simp only [Model.allMax, Model.cost, Model.round, hs, if_true, exceptional, Cost.join, max_val]
    exact max_le_max hom (max_le_max (d.local_ok 2 3).2 (d.local_ok 3 2).2)
  have hap : M.allMax phase ≤ val (exceptional z h).c := by
    simp only [Model.allMax, Model.cost, Model.round, hs, if_true, exceptional, Cost.join, max_val]
    exact max_le_max hop (max_le_max (d.local_ok 2 3).1 (d.local_ok 3 2).1)
  intro ex e he
  obtain ⟨hp,hm⟩ := sharp_max hs ex e he
  refine ⟨hp.trans hap, hm.trans ?_⟩
  split
  · exact ham
  exact hom

/-- Changing the trial leaves the reference recursion and all word weights fixed. -/
def useTrial (M : Model) (access : Bool) : Model :=
  { M with α := if access then 0 else M.α, β := if access then 0 else M.β }

theorem Data.coarse_ok (d : Data z h t M) (n : ℕ) (access : Bool) :
    Coarse (useTrial M access) n (val (coarseCost z h t n access)) := by
  cases access
  · exact d.joint_ok n n
  let R := useTrial M true
  obtain ⟨hp,hl,_⟩ := d.param.height d.good
  have hz := (val_pos hp).trans_le hl
  have hc : ‖M.h‖ + (1+‖M.h‖^2)/M.z.im ≤ val (simple z h) := by
    rw [simple, add_val]
    refine add_le_add d.bridge.bound (le_trans ?_ (ratio_bound _ _ hp))
    rw [add_val, val_Q]
    exact div_le_div₀ (add_nonneg zero_le_one (nn _)) (add_le_add le_rfl d.bridge.sq) (val_pos hp) hl
  have he := access_cost (M:=R) hz rfl rfl n
  exact ⟨he.1.trans hc, fun k hk => (he.2 k hk).trans hc⟩

end Virial.Grid
