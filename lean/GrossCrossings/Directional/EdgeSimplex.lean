import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The simplex of linearized endpoint inequalities

The first two coordinates straighten the wedge. The third is fixed
and the last is the slack in the lower bound on q. The remaining
inequality cuts out a weighted four-dimensional simplex. This file
checks the linear change of variables and the coefficient obtained
from the simplex formula. Differentiation and integration are separate.
-/

namespace GrossCrossings.Directional.Edge
noncomputable section

def M : ℝ := 4 / Real.sqrt 3
def D : ℝ := M - 2/M
def E : ℝ := 1/D + 1/M
def A (z : ℝ) : ℝ := 7*z/(10*M)
def B (z : ℝ) : ℝ := 8*z/(15*M)
def L (z : ℝ) : ℝ := 3*z/5

def s (a b : ℝ) : ℝ := a - (a+b)/3
def t (a b : ℝ) : ℝ := a+b
def v (z a q ε : ℝ) : ℝ := q - (z*a-ε)/M

theorem M_pos : 0 < M := by unfold M; positivity

theorem M_sq : M^2 = 16/3 := by
  rw [M,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

theorem D_eq : D = 10/(3*M) := by
  have h : D*M = 10/3 := by
    rw [D,sub_mul,div_mul_cancel₀ _ M_pos.ne']
    linarith only [M_sq]
  apply (eq_div_iff (mul_pos (by norm_num : (0:ℝ) < 3) M_pos).ne').mpr
  linarith only [h]

theorem D_pos : 0 < D := by
  rw [D_eq]
  have := M_pos
  positivity

theorem E_eq : E = 13/(5*M) := by
  rw [E,D_eq]
  have := M_pos
  field_simp
  linarith only [M_sq]

theorem weights_pos {z : ℝ} (hz : 0 < z) :
    0 < E ∧ 0 < A z ∧ 0 < B z ∧ 0 < L z := by
  rw [E_eq,A,B,L]
  have := M_pos
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

/-- Explicit inverse, with the third coordinate unchanged. -/
theorem recover (z a b q ε : ℝ) :
    s a b + t a b / 3 = a ∧ 2*t a b/3 - s a b = b ∧
    v z a q ε + (z*(s a b + t a b/3)-ε)/M = q := by
  unfold s t v
  constructor
  · ring
  constructor <;> ring

theorem realize (z S T V ε : ℝ) :
    let a := S + T/3
    let b := 2*T/3 - S
    let q := V + (z*a-ε)/M
    s a b = S ∧ t a b = T ∧ v z a q ε = V := by
  dsimp only [s,t,v]
  constructor
  · ring
  constructor <;> ring

/-- The last two slacks agree up to the positive scale D. -/
theorem slack (z a b l q ε : ℝ) :
    D * (E*ε - (A z*s a b + B z*t a b + L z*l + v z a q ε)) =
      ε - D*q - z*b/M^2 - (2*z/M)*l := by
  rw [E_eq,D_eq,A,B,L,s,t,v]
  have := M_pos
  field_simp
  linarith only [congrArg (fun u : ℝ => ε*u) M_sq]

/-- The equivalence is algebraic, with no sign restriction on ε or z.
Positive z makes the four weights strictly positive. -/
theorem simplex_iff (z a b l q ε : ℝ) :
    (0 ≤ a ∧ -a ≤ b ∧ b ≤ 2*a ∧ 0 ≤ l ∧
      -ε ≤ M*q - z*a ∧ -ε ≤ -D*q - z*b/M^2 - (2*z/M)*l) ↔
    (0 ≤ s a b ∧ 0 ≤ t a b ∧ 0 ≤ l ∧ 0 ≤ v z a q ε ∧
      A z*s a b + B z*t a b + L z*l + v z a q ε ≤ E*ε) := by
  have hv : 0 ≤ v z a q ε ↔ -ε ≤ M*q-z*a := by
    rw [v,sub_nonneg,div_le_iff₀ M_pos]
    constructor <;> intro h <;> linarith only [h]
  have hlast : A z*s a b + B z*t a b + L z*l + v z a q ε ≤ E*ε ↔
      -ε ≤ -D*q - z*b/M^2 - (2*z/M)*l := by
    rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left D_pos, slack]
    constructor <;> intro h <;> linarith only [h]
  rw [hlast,hv,s,t]
  constructor
  · rintro ⟨ha,hb,hc,hl,h₁,h₂⟩
    exact ⟨by linarith only [hc], by linarith only [hb], hl, h₁, h₂⟩
  · rintro ⟨hs,ht,hl,h₁,h₂⟩
    exact ⟨by linarith only [hs,ht], by linarith only [ht],
      by linarith only [hs], hl, h₁, h₂⟩

/-- The two linear losses exchange order at five thirteenths
of the available width. This holds for any real width. -/
theorem width_split (V T : ℝ) :
    M*V ≤ D*(T-V) ↔ V ≤ (5/13)*T := by
  have h : 5*M = 8*D := by
    rw [D_eq]
    have := M_pos
    field_simp
    linarith only [M_sq]
  have hV := congrArg (fun x : ℝ => x*V) h
  constructor
  · intro hle
    apply (mul_le_mul_iff_right₀ D_pos).mp
    linarith only [hV,hle]
  intro hle
  linarith only [hV, mul_le_mul_of_nonneg_left hle D_pos.le]

theorem simplex_split (z a b l q ε : ℝ) :
    let T := E*ε - A z*s a b - B z*t a b - L z*l
    M*v z a q ε ≤ D*(T - v z a q ε) ↔ v z a q ε ≤ (5/13)*T :=
  width_split _ _

theorem simplex_factor {z : ℝ} (hz : 0 < z) :
    E^4/(24*A z*B z*L z) = 13^4/(17920*z^3) := by
  rw [E_eq,A,B,L]
  have := M_pos
  field_simp
  linarith only [M_sq]

theorem endpoint_coefficient {z : ℝ} (hz : 0 < z) :
    3*Real.sqrt 3/(8*Real.pi*Real.sqrt z) * (E^4/(24*A z*B z*L z)) =
      3*Real.sqrt 3*13^4/(143360*Real.pi*z^3*Real.sqrt z) := by
  rw [simplex_factor hz]
  have := Real.pi_pos
  field_simp
  ring

end
end GrossCrossings.Directional.Edge
