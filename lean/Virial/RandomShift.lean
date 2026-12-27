import Virial.RandomAmplitude

/-!
# Coefficient shift and positive factors for the scalar amplitude

Work with ordinary coefficients. The operations below implement multiplication by
1 - aY and its reciprocal by recursions on the index. Every estimate is on a
finite partial sum, so evaluation needs no convergence theory for power series.
-/

noncomputable section
open Finset

namespace Virial.RandomMatching

/-- The signed sum obtained by inversion of the scalar triangular system. -/
def shiftedSum (q n j : ℕ) : ℝ :=
  ∑ l ∈ range (j+1), (-1 : ℝ)^(j-l) * ((n-l).choose (j-l) : ℝ) *
    (((q+1)*n-j+1).choose l : ℝ) / ((q : ℝ)+1)^l

namespace Shift

abbrev Seq := ℕ → ℝ

def unitSeq : Seq
  | 0 => 1
  | _ + 1 => 0

def Y (f : Seq) : Seq
  | 0 => 0
  | k + 1 => f k

def P (a : ℝ) (f : Seq) : Seq := fun k => f k - a * Y f k

def D (a : ℝ) (f : Seq) : Seq
  | 0 => f 0
  | k + 1 => f (k+1) + a * D a f k

def L (q : ℝ) (f : Seq) : Seq := P (q-1) (D q f)

def act (u : Seq → Seq) : ℕ → Seq → Seq
  | 0, f => f
  | m + 1, f => u (act u m f)

lemma P_D (a : ℝ) (f : Seq) : P a (D a f) = f := by
  funext k
  cases k <;> simp [P, Y, D]

lemma D_P (a : ℝ) (f : Seq) : D a (P a f) = f := by
  funext k
  induction k with
  | zero => simp [P, Y, D]
  | succ k ih => rw [D, ih]; simp [P, Y]

lemma P_P (a b : ℝ) (f : Seq) : P a (P b f) = P b (P a f) := by
  funext k
  cases k <;> simp [P, Y]; ring

lemma P_D_comm (a b : ℝ) (f : Seq) : P a (D b f) = D b (P a f) := by
  calc
    _ = D b (P b (P a (D b f))) := (D_P _ _).symm
    _ = _ := by rw [P_P b a, P_D]

lemma D_D (a b : ℝ) (f : Seq) : D a (D b f) = D b (D a f) := by
  calc
    _ = D b (P b (D a (D b f))) := (D_P _ _).symm
    _ = _ := by rw [P_D_comm b a, P_D]

lemma P_L (a q : ℝ) (f : Seq) : P a (L q f) = L q (P a f) := by
  unfold L
  rw [P_P a, P_D_comm a]

lemma D_L (a q : ℝ) (f : Seq) : D a (L q f) = L q (D a f) := by
  unfold L
  rw [← P_D_comm (q-1) a, D_D a q]

lemma L_add (q : ℝ) (f : Seq) (k : ℕ) : L q f k = f k + Y (D q f) k := by
  cases k <;> simp [L, P, D, Y]; ring

lemma P_L_add (q : ℝ) (f : Seq) (k : ℕ) : P q (L q f) k = P q f k + Y f k := by
  unfold L
  rw [P_P q (q-1), P_D]
  unfold P
  ring

lemma act_swap {u v : Seq → Seq} (h : ∀ f, u (v f) = v (u f)) (m : ℕ) (f : Seq) :
    act u m (v f) = v (act u m f) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [act, ih, h, act]

/-- Coefficients of (1-qY)^n L^m / (1+Y)^b. -/
def W (q : ℝ) (n m b : ℕ) : Seq :=
  act (D (-1)) b (act (P q) n (act (L q) m unitSeq))

lemma W_inc_n (q : ℝ) (n m b : ℕ) : W q (n+1) m b = P q (W q n m b) := by
  exact act_swap (fun f => (P_D_comm q (-1) f).symm) b (act (P q) n (act (L q) m unitSeq))

lemma W_inc_m (q : ℝ) (n m b : ℕ) : W q n (m+1) b = L q (W q n m b) := by
  change act (D (-1)) b (act (P q) n (L q (act (L q) m unitSeq))) = _
  rw [act_swap (P_L q q), act_swap (D_L (-1) q)]; rfl

lemma W_inc_b (q : ℝ) (n m b : ℕ) : W q n m (b+1) = D (-1) (W q n m b) := rfl

lemma W_inc_many (q : ℝ) (n m b s : ℕ) :
    W q n (m+s) b = act (L q) s (W q n m b) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [← Nat.add_assoc, W_inc_m, ih, act]

lemma W_zero (q : ℝ) (n m b : ℕ) : W q n m b 0 = 1 := by
  induction b with
  | succ b ih => rw [W_inc_b, D, ih]
  | zero =>
    induction n with
    | succ n ih => rw [W_inc_n]; simp [P, Y, ih]
    | zero =>
      induction m with
      | succ m ih => rw [W_inc_m, L_add, ih]; simp [Y]
      | zero => rfl

lemma W_poly (q : ℝ) (n d : ℕ) (h : n < d) : W q n 0 0 d = 0 := by
  induction n generalizing d with
  | zero => cases d with
    | zero => omega
    | succ d => rfl
  | succ n ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [W_inc_n]
      change W q n 0 0 (d+1) - q * W q n 0 0 d = 0
      rw [ih _ (by omega), ih _ (by omega)]
      ring

lemma W_base (q : ℝ) (n d b : ℕ) (h : n+1 = d+b) :
    W q n 0 b d = (-(q+1))^d * (n.choose d : ℝ) := by
  induction n generalizing d b with
  | zero =>
    cases d with
    | zero => simp [W_zero]
    | succ d =>
      have hb : b = 0 := by omega
      subst b
      rw [W_poly q 0 _ (by omega), Nat.choose_eq_zero_of_lt (by omega : 0 < d+1)]
      simp
  | succ n ih =>
    cases d with
    | zero => simp [W_zero]
    | succ d =>
      cases b with
      | zero =>
        rw [W_poly q _ _ (by omega), Nat.choose_eq_zero_of_lt (by omega : n+1 < d+1)]
        simp
      | succ b =>
        have he : W q (n+1) 0 (b+1) (d+1) =
            W q n 0 b (d+1) - (q+1) * W q n 0 (b+1) d := by
          rw [W_inc_n, W_inc_b]
          simp only [P, Y, D]
          ring
        rw [he, ih (d+1) b (by omega), ih d (b+1) (by omega), pow_succ]
        simp only [Nat.choose, Nat.cast_add]
        ring

def shell (q : ℝ) (n m d : ℕ) : ℝ :=
  ∑ l ∈ range (d+1), (m.choose l : ℝ) * (-(q+1))^(d-l) * ((n-l).choose (d-l) : ℝ)

lemma shell_zero (q : ℝ) (n d : ℕ) :
    shell q n 0 d = (-(q+1))^d * (n.choose d : ℝ) := by
  unfold shell
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega : 0 < d+1))]
  · simp
  · intro l _ hl
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hl)]
    simp

lemma shell_succ (q : ℝ) (n m d : ℕ) :
    shell q (n+1) (m+1) (d+1) = shell q (n+1) m (d+1) + shell q n m d := by
  have he (t : ℕ) : shell q (n+1) t (d+1) =
      (∑ l ∈ range (d+1), (t.choose (l+1) : ℝ) * (-(q+1))^(d-l) *
        ((n-l).choose (d-l) : ℝ)) + (-(q+1))^(d+1) * ((n+1).choose (d+1) : ℝ) := by
    unfold shell
    rw [sum_range_succ']
    simp
  rw [he, he, shell, add_right_comm, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  simp only [Nat.choose, Nat.cast_add]
  ring

lemma W_shell (q : ℝ) (n m d b : ℕ) (h : n+1 = d+b) (hd : d ≤ n) :
    W q n m b d = shell q n m d := by
  induction m generalizing n d with
  | zero => rw [shell_zero, W_base q n d b h]
  | succ m ih =>
    cases d with
    | zero => simp [W_zero, shell]
    | succ d =>
      cases n with
      | zero => omega
      | succ n =>
        have he : W q (n+1) (m+1) b (d+1) =
            W q (n+1) m b (d+1) + W q n m b d := by
          rw [W_inc_n, W_inc_m, P_L_add, W_inc_n, Y]
        rw [he, ih (n+1) (d+1) h hd, ih n d (by omega) (by omega), shell_succ]

/-- The coefficient shift, proved via two Pascal recursions. -/
theorem shift_identity (q n j : ℕ) (hjn : j ≤ n) :
    W q n ((q+1)*n-j+1) (n-j+1) j = ((q : ℝ)+1)^j * shiftedSum q n j := by
  rw [W_shell q n _ j (n-j+1) (by omega) hjn, shell, shiftedSum, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hlj := mem_range_succ_iff.mp hl
  have hp : ((q : ℝ)+1)^j = ((q : ℝ)+1)^(j-l) * ((q : ℝ)+1)^l := by
    rw [← pow_add, Nat.sub_add_cancel hlj]
  rw [hp, show -((q : ℝ)+1) = (-1 : ℝ) * (q+1) by ring, mul_pow]
  field_simp

/-! ### Algebraic positive factors -/

def U (q : ℝ) (m : ℕ) (f : Seq) : Seq := ∑ i ∈ range m, act (L q) i f
def V (q : ℝ) (m : ℕ) (f : Seq) : Seq := ∑ i ∈ range m, U q i f

lemma U_succ (q : ℝ) (m : ℕ) (f : Seq) :
    U q (m+1) f = U q m f + act (L q) m f := sum_range_succ _ _
lemma V_succ (q : ℝ) (m : ℕ) (f : Seq) :
    V q (m+1) f = V q m f + U q m f := sum_range_succ _ _

lemma D_zero (q : ℝ) : D q 0 = 0 := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => rw [D, ih]; simp

lemma D_add (a : ℝ) (f g : Seq) : D a (f+g) = D a f + D a g := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Pi.add_apply, D, D, D, ih]
    simp only [Pi.add_apply]
    ring

lemma D_Y (a : ℝ) (f : Seq) : D a (Y f) = Y (D a f) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [D, ih, Y, Y]
    cases k <;> simp [D, Y]

lemma act_L (q : ℝ) (m : ℕ) (f : Seq) (k : ℕ) :
    act (L q) m f k = f k + Y (D q (U q m f)) k := by
  induction m with
  | zero => cases k <;> simp [U, act, Y, D_zero]
  | succ m ih =>
    rw [act, L_add, ih, U_succ, D_add]
    cases k <;> simp [Y]; ring

lemma U_expand (q : ℝ) (m : ℕ) (f : Seq) (k : ℕ) :
    U q m f k = (m : ℝ) * f k + Y (D q (V q m f)) k := by
  induction m with
  | zero => cases k <;> simp [U, V, Y, D_zero]
  | succ m ih =>
    rw [U_succ, Pi.add_apply, ih, act_L, V_succ, D_add, Nat.cast_succ]
    cases k <;> simp [Y] <;> ring

lemma P_act_L (q : ℝ) (m : ℕ) (f : Seq) (k : ℕ) :
    P q (act (L q) m f) k = P q f k + Y (U q m f) k := by
  induction m with
  | zero => cases k <;> simp [U, act, Y]
  | succ m ih =>
    rw [act, P_L_add, ih, U_succ]
    cases k <;> simp [Y]; ring

lemma factor (q : ℝ) (m : ℕ) (f : Seq) (k : ℕ) :
    P q (act (L q) m f) k = f k + ((m : ℝ)-q) * Y f k + Y (Y (D q (V q m f))) k := by
  rw [P_act_L]
  cases k with
  | zero => simp [P, Y]
  | succ k => simp only [P, Y, U_expand]; ring

lemma factor_q (q : ℕ) (f : Seq) :
    P q (act (L q) q f) = f + Y (Y (D q (V q q f))) := by
  funext k
  rw [factor]
  simp

lemma factor_succ (q : ℕ) (f : Seq) :
    D (-1) (P q (act (L q) (q+1) f)) = f + Y (Y (D (-1) (D q (V q (q+1) f)))) := by
  have he : P q (act (L q) (q+1) f) = P (-1) f + Y (Y (D q (V q (q+1) f))) := by
    funext k
    rw [factor, Pi.add_apply, Nat.cast_succ]
    unfold P
    ring
  rw [he, D_add, D_P, D_Y, D_Y]

/-! ### Finite evaluation estimates -/

def mass (y : ℝ) (m : ℕ) (f : Seq) : ℝ := ∑ k ∈ range (m+1), y^k * f k
def Good (y : ℝ) (f : Seq) (a : ℝ) : Prop :=
  (∀ k, 0 ≤ f k) ∧ ∀ m, mass y m f ≤ a

lemma Good.add {f g : Seq} {a b y : ℝ} (hf : Good y f a) (hg : Good y g b) :
    Good y (f+g) (a+b) := by
  refine ⟨fun k => add_nonneg (hf.1 k) (hg.1 k), fun m => ?_⟩
  have he : mass y m (f+g) = mass y m f + mass y m g := by
    simp only [mass, Pi.add_apply, mul_add, sum_add_distrib]
  rw [he]
  exact add_le_add (hf.2 m) (hg.2 m)

lemma good_zero (y : ℝ) : Good y 0 0 := by simp [Good, mass]

lemma good_unit (y : ℝ) : Good y unitSeq 1 := by
  constructor
  · intro k
    cases k <;> simp [unitSeq]
  · intro m
    unfold mass
    rw [sum_range_succ']
    simp [unitSeq]

lemma Y_nonneg {f : Seq} (hf : ∀ k, 0 ≤ f k) (k : ℕ) : 0 ≤ Y f k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact hf k

lemma mass_Y_le {f : Seq} {y : ℝ} (hy : 0 ≤ y) (hf : ∀ k, 0 ≤ f k) (m : ℕ) :
    mass y m (Y f) ≤ y * mass y m f := by
  cases m with
  | zero => simp [mass, Y, mul_nonneg hy (hf 0)]
  | succ m =>
    have he : mass y (m+1) (Y f) = y * mass y m f := by
      unfold mass
      rw [sum_range_succ', mul_sum]
      simp only [Y, pow_succ', mul_assoc, mul_zero, add_zero]
    rw [he]
    refine mul_le_mul_of_nonneg_left ?_ hy
    have hs : mass y (m+1) f = mass y m f + y^(m+1) * f (m+1) := sum_range_succ _ _
    rw [hs]
    exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hy _) (hf _))

lemma Good.delay {f : Seq} {a y : ℝ} (hy : 0 ≤ y) (hf : Good y f a) :
    Good y (Y f) (y*a) :=
  ⟨Y_nonneg hf.1, fun m => (mass_Y_le hy hf.1 m).trans (mul_le_mul_of_nonneg_left (hf.2 m) hy)⟩

lemma good_rec {y a b c : ℝ} {f g : Seq} (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 < 1-a*y-b*y^2) (hf : Good y f c)
    (hr : ∀ k, g k = f k + a * Y g k + b * Y (Y g) k) :
    Good y g (c / (1-a*y-b*y^2)) := by
  have hg : ∀ k, 0 ≤ g k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have h₁ : 0 ≤ Y g k := by
        cases k with
        | zero => exact le_rfl
        | succ k => exact ih k (by omega)
      have h₂ : 0 ≤ Y (Y g) k := by
        cases k with
        | zero => exact le_rfl
        | succ k =>
          cases k with
          | zero => exact le_rfl
          | succ k => exact ih k (by omega)
      rw [hr k]
      exact add_nonneg (add_nonneg (hf.1 k) (mul_nonneg ha h₁)) (mul_nonneg hb h₂)
  refine ⟨hg, fun m => ?_⟩
  have hm : mass y m g = mass y m f + a * mass y m (Y g) + b * mass y m (Y (Y g)) := by
    unfold mass
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [hr k]
    ring
  have h₁ := mass_Y_le hy hg m
  have h₂ := (mass_Y_le hy (Y_nonneg hg) m).trans (mul_le_mul_of_nonneg_left h₁ hy)
  rw [le_div_iff₀ hd]
  linarith only [hm, hf.2 m, mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]

lemma good_D {q y a : ℝ} {f : Seq} (hq : 0 ≤ q) (hy : 0 ≤ y) (hd : 0 < 1-q*y)
    (hf : Good y f a) : Good y (D q f) (a / (1-q*y)) := by
  have hr (k : ℕ) : D q f k = f k + q * Y (D q f) k + 0 * Y (Y (D q f)) k := by
    cases k <;> simp [D, Y]
  simpa using good_rec hy hq (le_refl (0 : ℝ)) (by simpa using hd) hf hr

lemma good_ED {q y a : ℝ} {f : Seq} (hq : 1 ≤ q) (hy : 0 ≤ y) (hd : 0 < 1-q*y)
    (hf : Good y f a) : Good y (D (-1) (D q f)) (a / ((1-q*y)*(1+y))) := by
  let g := D (-1) (D q f)
  have he : P q (P (-1) g) = f := by unfold g; rw [P_D, P_D]
  have hr (k : ℕ) : g k = f k + (q-1) * Y g k + q * Y (Y g) k := by
    have h := congrFun he k
    cases k <;> simp only [P, Y] at h ⊢ <;> linarith only [h]
  have he' : (1-q*y)*(1+y) = 1-(q-1)*y-q*y^2 := by ring
  rw [he']
  exact good_rec hy (sub_nonneg.mpr hq) (by linarith : 0 ≤ q)
    (by rw [← he']; positivity) hf hr

def ell (q y : ℝ) : ℝ := 1 + y / (1-q*y)
def uSum (l : ℝ) (m : ℕ) : ℝ := ∑ i ∈ range m, l^i
def vSum (l : ℝ) (m : ℕ) : ℝ := ∑ i ∈ range m, uSum l i

lemma uSum_succ (l : ℝ) (m : ℕ) : uSum l (m+1) = uSum l m + l^m := sum_range_succ _ _
lemma vSum_succ (l : ℝ) (m : ℕ) : vSum l (m+1) = vSum l m + uSum l m := sum_range_succ _ _

lemma good_L {q y a : ℝ} {f : Seq} (hq : 0 ≤ q) (hy : 0 ≤ y) (hd : 0 < 1-q*y)
    (hf : Good y f a) : Good y (L q f) (ell q y * a) := by
  have he : L q f = f + Y (D q f) := funext (L_add q f)
  rw [he, show ell q y * a = a + y * (a / (1-q*y)) by unfold ell; ring]
  exact hf.add ((good_D hq hy hd hf).delay hy)

lemma good_act {q y a : ℝ} {f : Seq} (hq : 0 ≤ q) (hy : 0 ≤ y) (hd : 0 < 1-q*y)
    (hf : Good y f a) (m : ℕ) : Good y (act (L q) m f) (ell q y ^ m * a) := by
  induction m with
  | zero => simpa [act] using hf
  | succ m ih =>
    rw [act, pow_succ', mul_assoc]
    exact good_L hq hy hd ih

lemma good_U {q y a : ℝ} {f : Seq} (hq : 0 ≤ q) (hy : 0 ≤ y) (hd : 0 < 1-q*y)
    (hf : Good y f a) (m : ℕ) : Good y (U q m f) (uSum (ell q y) m * a) := by
  induction m with
  | zero => simpa [U, uSum] using good_zero y
  | succ m ih =>
    rw [U_succ, uSum_succ, add_mul]
    exact ih.add (good_act hq hy hd hf m)

lemma good_V {q y a : ℝ} {f : Seq} (hq : 0 ≤ q) (hy : 0 ≤ y) (hd : 0 < 1-q*y)
    (hf : Good y f a) (m : ℕ) : Good y (V q m f) (vSum (ell q y) m * a) := by
  induction m with
  | zero => simpa [V, vSum] using good_zero y
  | succ m ih =>
    rw [V_succ, vSum_succ, add_mul]
    exact ih.add (good_U hq hy hd hf m)

lemma scalar_factor {q y : ℝ} (hd : 0 < 1-q*y) (m : ℕ) :
    (1-q*y) * ell q y ^ m =
      1 + ((m : ℝ)-q)*y + y^2 * vSum (ell q y) m / (1-q*y) := by
  have hu (l : ℝ) (i : ℕ) : l^i = 1 + (l-1) * uSum l i := by
    induction i with
    | zero => simp [uSum]
    | succ i ih =>
      rw [uSum_succ, pow_succ]
      linarith only [ih]
  have hv (l : ℝ) (i : ℕ) : uSum l i = (i : ℝ) + (l-1) * vSum l i := by
    induction i with
    | zero => simp [uSum, vSum]
    | succ i ih =>
      rw [uSum_succ, vSum_succ, Nat.cast_succ]
      linarith only [ih, hu l i]
  rw [hu (ell q y) m, hv (ell q y) m]
  have he : ell q y - 1 = y/(1-q*y) := by unfold ell; ring
  rw [he]
  field_simp
  ring

lemma good_factor_q {q : ℕ} {y a : ℝ} {f : Seq} (hy : 0 ≤ y)
    (hd : 0 < 1-(q : ℝ)*y) (hf : Good y f a) :
    Good y (P q (act (L q) q f)) ((1-(q : ℝ)*y)*ell q y^q*a) := by
  have h₀ : 0 ≤ (q : ℝ) := by positivity
  have h := good_D h₀ hy hd (good_V h₀ hy hd hf q)
  rw [factor_q, scalar_factor hd q]
  have he : (1 + ((q : ℝ)-q)*y + y^2 * vSum (ell q y) q / (1-q*y)) * a =
      a + y*(y*(vSum (ell q y) q * a / (1-q*y))) := by ring
  rw [he]
  exact hf.add ((h.delay hy).delay hy)

lemma good_factor_succ {q : ℕ} {y a : ℝ} {f : Seq} (hq : 1 ≤ q) (hy : 0 ≤ y)
    (hd : 0 < 1-(q : ℝ)*y) (hf : Good y f a) :
    Good y (D (-1) (P q (act (L q) (q+1) f))) ((1-(q : ℝ)*y)*ell q y^(q+1)/(1+y)*a) := by
  have h₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h₀ : 0 ≤ (q : ℝ) := by positivity
  have h := good_ED h₁ hy hd (good_V h₀ hy hd hf (q+1))
  rw [factor_succ, scalar_factor hd (q+1), Nat.cast_succ]
  have he : (1 + ((q : ℝ)+1-q)*y + y^2 * vSum (ell q y) (q+1) / (1-q*y)) / (1+y) * a =
      a + y*(y*(vSum (ell q y) (q+1) * a / ((1-q*y)*(1+y)))) := by
    have ht : 0 < 1+y := by positivity
    field_simp
    ring
  rw [he]
  exact hf.add ((h.delay hy).delay hy)

/-- Each step introduces either a factor with q powers of L,
or a factor with q+1 powers and an extra denominator 1+Y. -/
lemma good_W {q : ℕ} {y : ℝ} (hq : 1 ≤ q) (hy : 0 ≤ y) (hd : 0 < 1-(q : ℝ)*y)
    (n b : ℕ) (hb : b ≤ n) :
    Good y (W q n (q*n+b) b) ((1-(q : ℝ)*y)^n * ell q y^(q*n+b) / (1+y)^b) := by
  induction n generalizing b with
  | zero =>
    have : b = 0 := by omega
    subst b
    simpa [W, act] using good_unit y
  | succ n ih =>
    cases b with
    | zero =>
      have h := good_factor_q hy hd (ih 0 (by omega))
      have he : q*(n+1)+0 = q*n+0+q := by ring
      rw [he, W_inc_n, W_inc_many, pow_succ (1-(q : ℝ)*y), pow_add (ell q y)]
      simpa only [pow_zero, div_one, mul_comm, mul_left_comm, mul_assoc] using h
    | succ b =>
      have h := good_factor_succ hq hy hd (ih b (by omega))
      have he : q*(n+1)+(b+1) = q*n+b+(q+1) := by ring
      rw [he, W_inc_b, W_inc_n, W_inc_many, pow_succ (1-(q : ℝ)*y),
        pow_add (ell q y), pow_succ (1+y)]
      convert h using 1
      have ht : 0 < 1+y := by positivity
      field_simp

lemma Good.coeff {f : Seq} {a y : ℝ} (hy : 0 ≤ y) (hf : Good y f a) (j : ℕ) :
    y^j * f j ≤ a := by
  refine le_trans ?_ (hf.2 j)
  exact single_le_sum (f := fun k : ℕ => y^k * f k)
    (fun k _ => mul_nonneg (pow_nonneg hy k) (hf.1 k)) (mem_range_succ_iff.mpr le_rfl)

lemma saddle_lt_one {q x : ℝ} (hq : 2 ≤ q) (hx : 0 < x) (hx₁ : x ≤ 1) :
    0 < saddle q x ∧ saddle q x < 1 := by
  have hq₀ : 0 < q := by linarith
  have hd : 4 ≤ q * (q+1-x) := by
    calc
      (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ q * (q+1-x) := mul_le_mul hq (by linarith) (by norm_num) hq₀.le
  have hd₀ : 0 < q * (q+1-x) := by linarith
  have hp : 0 < saddle q x := Real.sqrt_pos.mpr (div_pos hx hd₀)
  have hs : saddle q x ^ 2 < 1 := by
    unfold saddle
    rw [Real.sq_sqrt (div_pos hx hd₀).le, div_lt_one hd₀]
    linarith
  exact ⟨hp, by nlinarith⟩

lemma evaluation {q n j : ℕ} {v : ℝ} (hq : 2 ≤ q) (hj : 1 ≤ j) (hjn : j ≤ n)
    (hv : 0 < v) (hu : v < 1) :
    shiftedSum q n j ≤ amplitudeEval q n j v := by
  let c := 1 + ((q : ℝ)-1)*v
  let y := v/c
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hc : 0 < c := by
    unfold c
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hq₁) hv.le)
  have hy : 0 < y := div_pos hv hc
  have hd : 1-(q : ℝ)*y = (1-v)/c := by
    unfold y
    field_simp
    unfold c
    ring
  have ht : 1+y = (1+q*v)/c := by
    unfold y
    field_simp
    unfold c
    ring
  have h₁ : 0 < 1-v := sub_pos.mpr hu
  have h₂ : 0 < 1+(q : ℝ)*v := by positivity
  have hd₀ : 0 < 1-(q : ℝ)*y := by rw [hd]; positivity
  have hl : ell q y = 1/(1-v) := by
    unfold ell
    rw [hd]
    unfold y
    field_simp
    ring
  have hqn : j ≤ q*n := by
    have h := Nat.mul_le_mul_right n hq
    omega
  have hcast : (q : ℝ)*n-j = ((q*n-j : ℕ) : ℝ) := by
    rw [Nat.cast_sub hqn, Nat.cast_mul]
  have he : ((q+1)*n-j+1) = q*n+(n-j+1) := by rw [Nat.add_mul, one_mul]; omega
  have hb : n-j+1 ≤ n := by omega
  have hk := (good_W (by omega : 1 ≤ q) hy.le hd₀ n (n-j+1) hb).coeff hy.le j
  have hid := shift_identity q n j hjn
  rw [he] at hid
  rw [hid, ← mul_assoc] at hk
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < y^j * ((q : ℝ)+1)^j)).mp
  refine hk.trans_eq ?_
  have hpow : q*n+(n-j+1) = n+(q*n-j)+1 := by omega
  have hcp : c^(n-j) * c^j = c^n := by rw [← pow_add, Nat.sub_add_cancel hjn]
  unfold amplitudeEval
  rw [hcast, Real.rpow_natCast, hd, hl, ht, hpow]
  change ((1-v)/c)^n * (1/(1-v))^(n+(q*n-j)+1) / ((1+q*v)/c)^(n-j+1) =
    (v/c)^j * ((q : ℝ)+1)^j *
      (c / ((1-v)*(1+q*v)) / ((((q : ℝ)+1)*v)^j * (1-v)^(q*n-j) * (1+q*v)^(n-j)))
  rw [pow_succ (1/(1-v)), pow_add (1/(1-v)), pow_succ ((1+q*v)/c)]
  simp only [div_pow, mul_pow, one_pow]
  rw [← hcp]
  field_simp

end Shift

/-- The scalar majorant at the saddle, including the endpoint j=n. -/
theorem shiftedSum_le_amplitudeEval {q n j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) (hjn : j ≤ n) :
    shiftedSum q n j ≤ amplitudeEval q n j (saddle q ((j : ℝ) / n)) := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hj₀ : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  obtain ⟨hv, hu⟩ := Shift.saddle_lt_one (by exact_mod_cast hq : (2 : ℝ) ≤ q)
    (div_pos hj₀ hn₀) ((div_le_one hn₀).mpr (by exact_mod_cast hjn))
  exact Shift.evaluation hq hj hjn hv hu

/-- The inverse scalar sum is nonnegative despite its alternating formula. -/
theorem shiftedSum_nonneg {q n j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) (hjn : j ≤ n) :
    0 ≤ shiftedSum q n j := by
  have hb : n-j+1 ≤ n := by omega
  have h := (Shift.good_W (by omega : 1 ≤ q) (le_refl (0 : ℝ)) (by simp) n (n-j+1) hb).1 j
  have he : ((q+1)*n-j+1) = q*n+(n-j+1) := by rw [Nat.add_mul, one_mul]; omega
  rw [← he, Shift.shift_identity q n j hjn] at h
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < ((q : ℝ)+1)^j)).mp
  rw [mul_zero]
  exact h

/-- Scalar decay with the natural binomial dimension and no evaluation hypothesis. -/
theorem shifted_amplitude_le {q n j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) (hjn : j ≤ n) :
    Real.sqrt ((((q + 1) * n).choose j : ℝ) - (((q + 1) * n).choose (j - 1) : ℝ)) *
      shiftedSum q n j / ((q*n).choose j : ℝ) ≤
      2 * Real.exp 2 * Real.sqrt j * (2 * Real.sqrt q / ((q : ℝ)+1))^j :=
  amplitude_nat_le hq hj hjn (shiftedSum_le_amplitudeEval hq hj hjn)

end Virial.RandomMatching
