import Virial.ReturnEntry

/-!
# Induction at the first repeated center

Each completed block contributes one new target. Returns to older
targets are kept as complex sums until the block has been expanded.
The frontier at depth zero is artificial and is sent to infinity later.
-/
noncomputable section
namespace Virial.FirstReturn
open Crystal Spectral

variable {X : Type*} [DecidableEq X] {n : ℕ} {w : Wiring X n}
  {r : Port X n} {l : List (Port X n)} {M : Model} {U : TreeSpace (Port X n)}
  {S : Finset (Center X)} {D : Port X n → Disk} {c : Center X} {B : ℝ}

structure Recorded (M : Model) (r : Port X n) (l : List (Port X n))
    (S : Finset (Center X)) (D : Port X n → Disk) : Prop where
  all : ∀ y ∈ seen r l, ctr y ∈ S
  clean : ∀ y, ctr y ∉ S → D y = 0
  fixed : ∀ y, ctr y ∈ S → ticket M r l y = D y

theorem History.record (H : History M r l S D c) :
    Recorded M r l (insert c S) (D + onlyAt c (ticket M r l)) := by
  constructor
  · intro y hy
    rw [Finset.mem_insert, or_comm]
    exact H.all y hy
  · intro y hy
    simp only [Finset.mem_insert, not_or] at hy
    simp [onlyAt, hy.1, H.clean y hy.2]
  · intro y hy
    simp only [Pi.add_apply, onlyAt]
    by_cases h : ctr y = c
    · rw [if_pos h, H.clean y (by rw [h]; exact H.fresh), zero_add]
    · rw [if_neg h, add_zero]
      exact H.fixed y ((Finset.mem_insert.mp hy).resolve_left h)

theorem Recorded.next (H : Recorded M r l S D) {y : Port X n} (hf : ctr y ∉ S) :
    History M r (y::l) S D (ctr y) := by
  refine ⟨hf, ?_, H.clean, ?_⟩
  · intro x hx
    rw [seen_step] at hx
    rcases Finset.mem_insert.mp hx with rfl|ht
    · exact Or.inr rfl
    exact Or.inl (H.all x ht)
  · intro x hx
    rw [ticket_away M (show ctr y ≠ ctr x from fun he => hf (he.symm ▸ hx))]
    exact H.fixed x hx

theorem Bridge.discard {d e : Disk} {s b : ℝ}
    (hb : Bridge M w r U l (d + e + rad s)) (he : size e ≤ b) :
    Bridge M w r U l (d + rad (s+b)) := by
  have hs : Safe (-e.1,b-e.2) := by
    change ‖-e.1‖ ≤ b-e.2
    rw [norm_neg, le_sub_iff_add_le]
    exact he
  have hi := hb.weaken hs
  rwa [show d + e + rad s + (-e.1,b-e.2) = d + rad (s+b) by
    apply Prod.ext <;> simp [rad]; ring] at hi

theorem Allowance.bound {ex : Bool} (ha : Allowance M w ex B)
    (hp : Passage r l (ctr (tip r l)) ex) (S : Finset (Center X)) (k : ℕ) :
    size (hit w (M.turns n) k (insert (ctr (tip r l)) S)
      (onlyAt (ctr (tip r l)) (ticket M r l)) (tip r l)) ≤ B := by
  apply ha
  intro y he
  rw [← he] at hp
  exact ticket_cases M hp (label y)

/-- Account for all hit groups with at most k remaining bridge attempts.
The term tail covers the frontier and all groups whose first departure
is strictly later than the current one. -/
theorem Solution.follow (hu : Solution (children w.graph r) M.z U) (ref : Reference M n)
    (hb : 0 ≤ B) (ha : Allowance M w false B)
    (k : ℕ) (hv : Valid w.graph r l) (H : Recorded M r l S D) :
    Bridge M w r U l (hit w (M.turns n) k S D (tip r l) + rad (M.tail n B k)) := by
  induction k generalizing l S D with
  | zero =>
    rw [hit, zero_add, Model.tail]
    exact hu.frontier hv
  | succ k ih =>
    let y := w.mate (tip r l)
    by_cases hy : ctr y ∈ S
    · have hh := hu.crossing hv
      rw [H.fixed _ hy] at hh
      simp only [hit, if_pos (show ctr (w.mate (tip r l)) ∈ S from hy)]
      exact hh.weaken (safe_rad (tail_nn _ _ hb _))
    · have hf (i : Color n) : site (ctr y) i ∉ seen r l :=
        fun h => hy (H.all (site (ctr y) i) h)
      let d (i : Color n) := hit w (M.turns n) k (insert (ctr y) S) D (site (ctr y) i)
      have hex : Exits M w r U S D (ctr y)
          (fun i => d i + rad (M.tail n B k + B)) := by
        intro l' i hv' ht H' hp
        have hi := ih hv' H'.record
        rw [hit_add] at hi
        have he : Passage r l' (ctr (tip r l')) false := by rw [ht]; exact hp
        have hc := ha.bound he S k
        rw [ht, ctr_site] at hc
        rw [ht] at hi
        exact hi.discard hc
      have entry := hu.arrival ref hv (y:=y) rfl hf (H.next hy) hex
      rw [gather_add, gather_ratio] at entry
      simp only [hit, if_neg (show ctr (w.mate (tip r l)) ∉ S from hy), Model.tail]
      exact entry

end Virial.FirstReturn
