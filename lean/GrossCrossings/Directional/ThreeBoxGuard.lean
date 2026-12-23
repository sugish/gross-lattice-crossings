import GrossCrossings.Directional.ThreeMarkPerturb
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Transporting the three coordinates of a short frame

The inner box has constant margins for the two length coordinates
and a larger margin near R = 0 for the angle. The comparison concerns
the transported vectors themselves. Identifying the minimizing lines
after transport also requires the lattice argument.
-/

namespace GrossCrossings.Directional.ThreeBoxGuard

open Real Set ThreeMarkPerturb
open scoped RealInnerProductSpace

noncomputable section

def R (s t : ℝ) := (s/t)^4
def Q (t b : ℝ) := (t/b)^6

def Distort (δ x x' : ℝ) : Prop := exp (-δ) * x ≤ x' ∧ x' ≤ exp δ * x

variable {δ x y x' y' s t s' t' b : ℝ}


theorem Distort.pos (h : Distort δ x x') (hx : 0 < x) : 0 < x' :=
  lt_of_lt_of_le (mul_pos (exp_pos _) hx) h.1

theorem Distort.ratio (h : Distort δ x x') (h' : Distort δ y y')
    (hx : 0 < x) (hy : 0 < y) :
    Distort (2*δ) (x/y) (x'/y') := by
  have hp := h'.pos hy
  constructor
  · rw [show -(2*δ) = -δ - δ by ring, exp_sub,div_mul_div_comm]
    exact div_le_div₀ (h.pos hx).le h.1 hp h'.2
  · rw [show 2*δ = δ - -δ by ring, exp_sub,div_mul_div_comm]
    exact div_le_div₀ (by positivity) h.2 (by positivity) h'.1

theorem Distort.pow (h : Distort δ x x') (hx : 0 < x) (n : ℕ) :
    Distort ((n:ℝ)*δ) (x^n) (x'^n) := by
  have hp := h.pos hx
  unfold Distort
  rw [← mul_neg,exp_nat_mul,exp_nat_mul,← mul_pow,← mul_pow]
  exact ⟨pow_le_pow_left₀ (by positivity) h.1 n,pow_le_pow_left₀ hp.le h.2 n⟩

theorem Distort.change (h : Distort δ x x') (hd : 0 ≤ δ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |x'-x| ≤ exp δ - 1 := by
  have hplus := add_one_le_exp δ
  have hminus := add_one_le_exp (-δ)
  have haux := mul_le_mul_of_nonneg_right hminus hx
  apply abs_le.mpr
  constructor
  · linarith only [h.1,haux,hplus,mul_le_mul_of_nonneg_left hx' hd]
  · have h1 : 0 ≤ exp δ - 1 := by linarith
    linarith only [h.2,mul_le_mul_of_nonneg_left hx' h1]

private theorem exp_bound (hd : 0 < δ) (hd' : δ ≤ 1/10) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 8) : exp (a*δ)-1 < 20*δ := by
  have h : |a*δ| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; nlinarith
  have he := (le_abs_self _).trans (abs_exp_sub_one_le h)
  rw [abs_of_nonneg (mul_nonneg ha hd.le)] at he
  nlinarith

theorem lengths (hd : 0 < δ) (hd' : δ ≤ 1/10)
    (hs : 0 < s) (hst : s ≤ t) (htb : t ≤ b)
    (ds : Distort δ s s') (dt : Distort δ t t') :
    (|R s' t' - R s t| ≤ exp (8*δ)-1 ∧ exp (8*δ)-1 < 20*δ) ∧
    (|Q t' b - Q t b| ≤ exp (6*δ)-1 ∧ exp (6*δ)-1 < 20*δ) := by
  have ht := hs.trans_le hst
  have hb := ht.trans_le htb
  have dr : Distort (8*δ) (R s t) (R s' t') := by
    simpa only [R,Nat.cast_ofNat,← mul_assoc,show (4:ℝ)*2 = 8 by norm_num]
      using (ds.ratio dt hs ht).pow (by positivity) 4
  have df : Distort δ (t/b) (t'/b) := by
    constructor
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right dt.1 hb.le
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right dt.2 hb.le
  have dq : Distort (6*δ) (Q t b) (Q t' b) := by
    simpa only [Q,Nat.cast_ofNat] using df.pow (by positivity) 6
  exact ⟨⟨dr.change (by positivity) (by unfold R; positivity)
    (pow_le_one₀ (by positivity) ((div_le_one ht).mpr hst)),
    exp_bound hd hd' (by norm_num) (by norm_num)⟩,
    ⟨dq.change (by positivity) (by unfold Q; positivity)
      (pow_le_one₀ (by positivity) ((div_le_one hb).mpr htb)),
      exp_bound hd hd' (by norm_num) (by norm_num)⟩⟩

/-- Squaring the length comparison loses at most 3δ. -/
theorem squared (hd : 0 < δ) (hd' : δ ≤ 1/10) (hx : 0 ≤ x) (hx' : 0 ≤ x')
    (h : Distort δ x x') :
    (1-3*δ)*x^2 ≤ x'^2 ∧ x'^2 ≤ (1+3*δ)*x^2 := by
  have hl := pow_le_pow_left₀ (by positivity) h.1 2
  have hu := pow_le_pow_left₀ hx' h.2 2
  rw [mul_pow,← exp_nat_mul,Nat.cast_ofNat] at hl hu
  have ht : |2*δ| ≤ 1 := by rw [abs_of_pos (by positivity)]; linarith
  have he := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le ht)
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right
      (by linarith [add_one_le_exp (2 * -δ)]) (sq_nonneg x)) hl
  · exact hu.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg x))

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (A : E →ₗ[ℝ] F) {v z : E}

/-- The angular margin grows only as R to the power −1/2. -/
theorem angle (hd : 0 < δ) (hd' : δ ≤ 1/10)
    (hA : ∀ x, Distort δ ‖x‖ ‖A x‖)
    (hs : 0 < ‖v‖) (hst : ‖v‖ ≤ ‖z‖) (hu : mark v z ≤ 1) :
    |mark (A v) (A z) - mark v z| ≤ 18 * δ / √(R ‖v‖ ‖z‖) := by
  have ht := hs.trans_le hst
  have h' := ThreeMarkPerturb.bound A
    (fun x => squared hd hd' (norm_nonneg x) (norm_nonneg (A x)) (hA x))
    (by positivity) (by linarith) (div_pos hs ht) ((div_le_one ht).mpr hst)
    hs (by rw [div_mul_cancel₀ _ ht.ne']) hu
  have hsqrt : √(R ‖v‖ ‖z‖) = (‖v‖/‖z‖)^2 := by
    unfold R
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sqrt_sq (sq_nonneg _)]
  rw [hsqrt]
  exact h'.trans_eq (by ring)

/-- Only the upper faces of the ambient unit cube are needed here. -/
structure Box where
  r₀ : ℝ
  r₁ : ℝ
  q₀ : ℝ
  q₁ : ℝ
  u₀ : ℝ
  u₁ : ℝ
  hr : r₁ ≤ 1
  hq : q₁ ≤ 1
  hu : u₁ ≤ 1

def Core (B : Box) (δ r q u : ℝ) : Prop :=
  r ∈ Ioc (B.r₀+40*δ) (B.r₁-40*δ) ∧ q ∈ Ioc (B.q₀+40*δ) (B.q₁-40*δ) ∧
    u ∈ Ioc (B.u₀+40*δ/√r) (B.u₁-40*δ/√r)

def Inside (B : Box) (r q u : ℝ) : Prop :=
  r ∈ Ioo B.r₀ B.r₁ ∧ q ∈ Ioo B.q₀ B.q₁ ∧ u ∈ Ioo B.u₀ B.u₁

variable {B : Box} {u u' : ℝ}

private theorem inside_of_change {a b r r' e : ℝ} (h : r ∈ Ioc (a+e) (b-e))
    (h' : |r'-r| < e) : r' ∈ Ioo a b := by
  obtain ⟨ha,hb⟩ := h
  obtain ⟨hl,hr⟩ := abs_lt.mp h'
  constructor <;> linarith

/-- A scalar guard for the open target box and the strict inequalities
used to reidentify the minimizing lines. -/
theorem guard (hd : 0 < δ) (hd' : δ ≤ 1/10)
    (hs : 0 < s) (hst : s ≤ t) (htb : t ≤ b)
    (ds : Distort δ s s') (dt : Distort δ t t')
    (h : Core B δ (R s t) (Q t b) u)
    (hu : |u'-u| ≤ 18*δ / √(R s t)) :
    Inside B (R s' t') (Q t' b) u' ∧ s' < t' ∧ t' < b ∧ u' < 1 := by
  have ht := hs.trans_le hst
  have hb := ht.trans_le htb
  have ht' := dt.pos ht
  have hr : 0 < √(R s t) := by unfold R; positivity
  obtain ⟨⟨hr₁,hr₂⟩,⟨hq₁,hq₂⟩⟩ := lengths hd hd' hs hst htb ds dt
  have hR := inside_of_change h.1 (hr₁.trans_lt (hr₂.trans (by linarith)))
  have hQ := inside_of_change h.2.1 (hq₁.trans_lt (hq₂.trans (by linarith)))
  have hU := inside_of_change h.2.2 (hu.trans_lt
    (div_lt_div_of_pos_right (by linarith) hr))
  refine ⟨⟨hR,hQ,hU⟩,?_,?_,hU.2.trans_le B.hu⟩
  · by_contra! hle
    exact (hR.2.trans_le B.hr).not_ge (one_le_pow₀ ((one_le_div ht').mpr hle))
  · by_contra! hle
    exact (hQ.2.trans_le B.hq).not_ge (one_le_pow₀ ((one_le_div hb).mpr hle))

/-- The inner-box implication for the transported pair. There is no
separate small-angle assumption and no auxiliary lower bound on R. -/
theorem transport (hd : 0 < δ) (hd' : δ ≤ 1/10)
    (hA : ∀ x, Distort δ ‖x‖ ‖A x‖)
    (hs : 0 < ‖v‖) (hst : ‖v‖ ≤ ‖z‖) (htb : ‖z‖ ≤ b)
    (h : Core B δ (R ‖v‖ ‖z‖) (Q ‖z‖ b) (mark v z)) :
    Inside B (R ‖A v‖ ‖A z‖) (Q ‖A z‖ b) (mark (A v) (A z)) ∧
      ‖A v‖ < ‖A z‖ ∧ ‖A z‖ < b ∧ mark (A v) (A z) < 1 := by
  have hu : mark v z ≤ 1 :=
    h.2.2.2.trans ((sub_le_self _ (by positivity)).trans B.hu)
  exact guard hd hd' hs hst htb (hA v) (hA z) h (angle A hd hd' hA hs hst hu)

end
end GrossCrossings.Directional.ThreeBoxGuard
