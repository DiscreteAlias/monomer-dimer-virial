import Virial.DirectionBound
import Virial.CircleDirections
import Virial.ImageTests

/-! Transport the check on stored boxes to a uniform statement on the
circle. The same row supplies the domain, image and both inequalities. -/
namespace Virial.Grid
open scoped ComplexConjugate

variable {d : Comparison} {e : Test} {n : ℕ} {l k : List ℕ}

theorem Comparison.checked {a : ℕ}
    (hc : d.check e.target n l (l.map e.image) = true) (ha : a ∈ l)
    (hs : (tile a).side ≠ 4) :
    d.test e.target (decode n a).domain (e.image a) = true := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, check, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hc
    rcases List.mem_cons.mp ha with rfl|ht
    · exact hc.1.resolve_left hs
    exact ih hc.2 ht

/-- A quantitative margin for the actual density, with the scaled
comparison constant gamma. The common positive rescaling is immaterial. -/
def Comparison.Boundary (d : Comparison) (e : Test) (f : ℂ → ℂ) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 →
    val d.reserve < ((f (d.point u)-e.target.center) * conj (d.gamma*u^2)).re ∧
    ‖f (d.point u)‖ < val e.cutoff

theorem Comparison.boundary {f : ℂ → ℂ}
    (partition : chain n (roundCurve d.x d.y) 0 l = true) (cert : Certified e l k)
    (ok : d.check e.target n l (k.map unpack) = true)
    (encloses : ∀ a ∈ l, ∀ z, (decode n a).domain.has z → (e.image a).has (f z)) :
    d.Boundary e f := by
  rw [← cert.ordered] at ok
  intro u hu
  obtain ⟨j,hj,t,ht,he⟩ := all_arcs hu
  obtain ⟨a,ha,hs,hz⟩ := covers_piece partition (show j < 5 by omega) ht
  rw [round_point d hj, he] at hz
  have hc := checked ok ha (by omega)
  have hx := encloses a ha _ hz
  exact ⟨directional (d:=d) (u:=u) hz hu hc hx,
    (Test.accepted (List.all_eq_true.mp cert.valid a ha) hx).1⟩

end Virial.Grid
