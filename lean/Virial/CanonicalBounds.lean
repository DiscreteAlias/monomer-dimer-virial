import Virial.TiltedCounts
import Virial.MatchingLimit

/-! Bounds at a prescribed matching size using two displaced log activities.
The strict comparisons are only required at the three indicated points. -/
noncomputable section
namespace Virial.Dimer
open Real

def loss (v : ℝ) := log (v+1) / v

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (s : Finset V)

/-- Entropy per vertex at fixed size. The limit theorem separately proves
eventual positivity, since the real logarithm in Lean is total. -/
def specific (i : ℕ) := log (count G s i : ℝ) / s.card

/-- Finite Legendre objective written in log activity. -/
def cost (i : ℕ) (x : ℝ) := logPressure G s (exp x) - (i : ℝ) / s.card * x

private def score (i k : ℕ) (x : ℝ) :=
  specific G s k + ((k : ℝ) / s.card - (i : ℝ) / s.card) * x

private theorem score_eq (i : ℕ) {k : ℕ} (hk : 0 < count G s k) (x : ℝ) :
    score G s i k x =
      log (weight G s (exp x) k) / s.card - (i : ℝ) / s.card * x := by
  have hn : (count G s k : ℝ) ≠ 0 := by positivity
  rw [score,specific,weight,log_mul hn (by positivity),log_pow,log_exp]
  ring

private theorem score_le (i : ℕ) {k : ℕ} (hk : 0 < count G s k) (x : ℝ) :
    score G s i k x ≤ cost G s i x := by
  rw [score_eq G s i hk,cost,logPressure]
  refine sub_le_sub ?_ le_rfl
  exact div_le_div_of_nonneg_right (log_le_log
    ((weight_pos G s (exp_pos x)).mpr hk) (weight_le_Z G s (exp_pos x) hk)) (by positivity)

theorem specific_le {i : ℕ} (hi : 0 < count G s i) (x : ℝ) :
    specific G s i ≤ cost G s i x := by
  simpa only [score,sub_self,zero_mul,add_zero] using score_le G s i hi x

private theorem peak_bound (i : ℕ) (x : ℝ) :
    ∃ k, 0 < count G s k ∧ cost G s i x ≤ score G s i k x + loss s.card := by
  obtain ⟨k,hk,hw⟩ := peak G s (exp_pos x)
  refine ⟨k,hk,?_⟩
  have h := log_le_log (Z_pos G s (exp_pos x).le) hw
  rw [log_mul (by positivity) ((weight_pos G s (exp_pos x)).mpr hk).ne'] at h
  rw [score_eq G s i hk,cost,logPressure,loss]
  have hh := div_le_div_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) s.card)
  rw [add_div] at hh
  linarith only [hh]

/-- A larger displaced objective forces the dominant size to be on
the same side of the prescribed size as the displacement. -/
private theorem displaced (i : ℕ) (x d : ℝ)
    (h : cost G s i x + loss s.card < cost G s i (x+d)) :
    ∃ k, 0 < count G s k ∧
      0 < ((k : ℝ) / s.card - (i : ℝ) / s.card) * d ∧
      cost G s i x < score G s i k x + ((k : ℝ) / s.card - (i : ℝ) / s.card) * d := by
  obtain ⟨k,hk,he⟩ := peak_bound G s i (x+d)
  have hl := score_le G s i hk x
  rw [score,mul_add] at he
  refine ⟨k,hk,?_⟩
  rw [score] at hl ⊢
  constructor <;> linarith only [he,h,hl]

private theorem right_peak (i : ℕ) (x d : ℝ) (hd : 0 < d)
    (h : cost G s i x + loss s.card < cost G s i (x+d)) :
    ∃ k, 0 < count G s k ∧ i ≤ k ∧ cost G s i x - d ≤ score G s i k x := by
  obtain ⟨k,hk,hl,he⟩ := displaced G s i x d h
  have hn : (0 : ℝ) ≤ s.card := by positivity
  have hi : i < k := by
    by_contra! hki
    have h' := div_le_div_of_nonneg_right (Nat.cast_le.mpr hki) hn
    exact hl.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') hd.le)
  have hv : (0 : ℝ) < s.card := by exact_mod_cast (Nat.zero_le i).trans_lt (hi.trans_le (count_le_vertices G hk))
  have hu : (k : ℝ) / s.card ≤ 1 := (div_le_one hv).mpr (by exact_mod_cast count_le_vertices G hk)
  have h0 : 0 ≤ (i : ℝ) / s.card := by positivity
  have hb := mul_le_mul_of_nonneg_right ((sub_le_self _ h0).trans hu) hd.le
  exact ⟨k,hk,hi.le,by linarith only [he,hb]⟩

private theorem compare_weight (i : ℕ) (x : ℝ) {k : ℕ} (hk : 0 < count G s k)
    (hw : weight G s (exp x) k ≤ weight G s (exp x) i) :
    0 < count G s i ∧ score G s i k x ≤ specific G s i := by
  have hp := (weight_pos G s (exp_pos x)).mpr hk
  have hi := (weight_pos G s (exp_pos x)).mp (hp.trans_le hw)
  refine ⟨hi,?_⟩
  have he : score G s i i x = specific G s i := by simp [score]
  rw [← he,score_eq G s i hk,score_eq G s i hi]
  refine sub_le_sub ?_ le_rfl
  exact div_le_div_of_nonneg_right (log_le_log hp hw) (by positivity)

variable [G.LocallyFinite]

/-- One displaced activity suffices for feasibility, including at density zero. -/
theorem feasible (i : ℕ) (x d : ℝ) (hd : 0 < d)
    (h : cost G s i x + loss s.card < cost G s i (x+d)) : 0 < count G s i := by
  obtain ⟨k,hk,hi,_⟩ := right_peak G s i x d hd h
  rcases weight_between G s (exp_pos x) (Nat.zero_le i) hi with hw | hw
  · exact (compare_weight G s i x (k := 0) (by rw [count_zero]; exact Nat.one_pos) hw).1
  · exact (compare_weight G s i x hk hw).1

theorem sandwich (i : ℕ) (x d : ℝ) (hd : 0 < d)
    (hL : cost G s i x + loss s.card < cost G s i (x + -d))
    (hR : cost G s i x + loss s.card < cost G s i (x+d)) :
    0 < count G s i ∧ cost G s i x - d ≤ specific G s i ∧ specific G s i ≤ cost G s i x := by
  obtain ⟨l,hl,hil,he⟩ := right_peak G s i x d hd hR
  obtain ⟨k,hk,hs,hf⟩ := displaced G s i x (-d) hL
  have hv : i ≤ s.card := hil.trans (count_le_vertices G hl)
  have hki : k < i := by
    by_contra! hik
    have h' : (i : ℝ) / s.card ≤ (k : ℝ) / s.card :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hik) (by positivity)
    exact hs.not_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h') (neg_nonpos.mpr hd.le))
  have hp : (0 : ℝ) < s.card := by exact_mod_cast (Nat.zero_le k).trans_lt (hki.trans_le hv)
  have hu : (i : ℝ) / s.card ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hv)
  have h0 : 0 ≤ (k : ℝ) / s.card := by positivity
  have hb := mul_le_mul_of_nonneg_right ((sub_le_self _ h0).trans hu) hd.le
  have ha : cost G s i x - d ≤ score G s i k x := by linarith only [hf,hb]
  rcases weight_between G s (exp_pos x) hki.le hil with hw | hw
  · obtain ⟨hi,hc⟩ := compare_weight G s i x hk hw
    exact ⟨hi,ha.trans hc,specific_le G s hi x⟩
  · obtain ⟨hi,hc⟩ := compare_weight G s i x hl hw
    exact ⟨hi,he.trans hc,specific_le G s hi x⟩

end Virial.Dimer
