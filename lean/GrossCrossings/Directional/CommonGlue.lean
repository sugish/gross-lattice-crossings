import GrossCrossings.Directional.MarkedPlane

/-!
# Two integral completions of a common plane of determinant 24p

Write n = 24N - 1, s = 24S - r² and H(x,y) = n x² + 2r xy + s y².
The two choices of last column have final off-diagonal residues 1 and 5
modulo 12. Both adjugates restrict to H, and only the common plane can
contribute below p/6. Short independent vectors and the symmetry group
of H are the two geometric inputs to the inequivalence argument.
-/
open Matrix
namespace GrossCrossings.Directional.Glue

def n (N : ℤ) := 24*N - 1
def s (S r : ℤ) := 24*S - r^2

def one (N S r : ℤ) := polar 6 S 0 N r 1
def five (N S r : ℤ) := polar 6 (S+r^2) (2*r) (N+1) (5*r) 5

def binary (N S r x y : ℤ) : ℤ :=
  n N*x^2 + 2*r*x*y + s S r*y^2

/-- Evaluate the Gram matrix G on column (x,y,z). -/
def value (G : Mat) (x y z : ℤ) : ℤ :=
  x*(G 0 0*x + G 0 1*y + G 0 2*z) +
  y*(G 1 0*x + G 1 1*y + G 1 2*z) +
  z*(G 2 0*x + G 2 1*y + G 2 2*z)

variable {N S r p : ℤ}

theorem completions (hD : n N * s S r - r^2 = 24*p) :
    (one N S r).det = 2*p ∧ (five N S r).det = 2*p ∧
    markedGram (one N S r) = (s S r, n N, r) ∧
    markedGram (five N S r) = (s S r, n N, r) := by
  unfold n s at hD
  simp only [one, five, entries, n, s, Prod.mk.injEq]
  simp only [polar, Matrix.det_fin_three, Matrix.cons_val, Matrix.of_apply]
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> linarith only [hD]

theorem common (N S r x y : ℤ) :
    value (one N S r).adjugate x y 0 = binary N S r x y ∧
    value (five N S r).adjugate x y 0 = binary N S r x y := by
  simp only [value, binary, one, five, n, s, polar, Matrix.adjugate_fin_three,
    Matrix.cons_val, Matrix.of_apply]
  constructor <;> ring

private theorem nonneg (hp : 0 < p) (hn : 0 < n N)
    (hD : n N * s S r - r^2 = 24*p) (u v : ℤ) :
    0 ≤ binary N S r u v := by
  have h : n N * binary N S r u v = (n N*u + r*v)^2 + 24*p*v^2 := by
    rw [← hD, binary]
    ring
  apply nonneg_of_mul_nonneg_right _ hn
  rw [h]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by omega) (sq_nonneg _))

/-- Completing the square in the plane coordinates keeps integer coefficients. -/
theorem heights (hD : n N * s S r - r^2 = 24*p) (x y z : ℤ) :
    144*value (one N S r).adjugate x y z =
      binary N S r (12*x-r*z) (12*y-z) + 24*p*z^2 ∧
    144*value (five N S r).adjugate x y z =
      binary N S r (12*x-5*r*z) (12*y-5*z) + 24*p*z^2 := by
  rw [← hD]
  simp only [value, binary, one, five, n, s, polar, Matrix.adjugate_fin_three,
    Matrix.cons_val, Matrix.of_apply]
  constructor <;> ring

theorem off_plane (hp : 0 < p) (hn : 0 < n N)
    (hD : n N * s S r - r^2 = 24*p) (x y z : ℤ) (hz : z ≠ 0) :
    p ≤ 6*value (one N S r).adjugate x y z ∧
    p ≤ 6*value (five N S r).adjugate x y z := by
  obtain ⟨h₁,h₅⟩ := heights hD x y z
  have hz' : 1 ≤ z^2 := by have := sq_pos_of_ne_zero hz; omega
  have h := mul_le_mul_of_nonneg_left hz' hp.le
  constructor
  · linarith only [h₁, h, nonneg hp hn hD (12*x-r*z) (12*y-z)]
  · linarith only [h₅, h, nonneg hp hn hD (12*x-5*r*z) (12*y-5*z)]

/-- The vector sets on each shell below p/6 are literally equal. -/
theorem same_shell (hp : 0 < p) (hn : 0 < n N)
    (hD : n N * s S r - r^2 = 24*p) {m : ℤ} (hm : 6*m < p) (x y z : ℤ) :
    value (one N S r).adjugate x y z = m ↔ value (five N S r).adjugate x y z = m := by
  by_cases hz : z = 0
  · rw [hz, (common N S r x y).1, (common N S r x y).2]
  obtain ⟨h₁,h₅⟩ := off_plane hp hn hD x y z hz
  omega



private theorem transport {G H Q : Mat} (he : H = Qᵀ * G * Q) (x y : ℤ) :
    value H x y 0 = value G (Q 0 0*x+Q 0 1*y) (Q 1 0*x+Q 1 1*y) (Q 2 0*x+Q 2 1*y) := by
  rw [he]
  simp only [value, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

def ShortPair (N S r p : ℤ) : Prop :=
  ∃ a b c d : ℤ, a*d-b*c ≠ 0 ∧ 6*binary N S r a b < p ∧ 6*binary N S r c d < p

def Rigid (N S r : ℤ) : Prop :=
  ∀ a b c d : ℤ, (∀ x y, binary N S r (a*x+b*y) (c*x+d*y) = binary N S r x y) →
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ a = e ∧ b = 0 ∧ c = 0 ∧ d = e

private theorem plane_preserved (hp : 0 < p) (hn : 0 < n N)
    (hD : n N * s S r - r^2 = 24*p) (hshort : ShortPair N S r p)
    {Q : Mat} (he : (five N S r).adjugate = Qᵀ * (one N S r).adjugate * Q) :
    Q 2 0 = 0 ∧ Q 2 1 = 0 := by
  have small (x y : ℤ) (h : 6*binary N S r x y < p) : Q 2 0*x+Q 2 1*y = 0 := by
    by_contra! hne
    have hl := (off_plane hp hn hD (Q 0 0*x+Q 0 1*y) (Q 1 0*x+Q 1 1*y) _ hne).1
    rw [← transport he, (common N S r x y).2] at hl
    omega
  obtain ⟨a,b,c,d,hdet,h₁,h₂⟩ := hshort
  have e₁ := small a b h₁
  have e₂ := small c d h₂
  constructor
  · apply mul_left_cancel₀ hdet
    linarith only [congrArg (fun t : ℤ => t*d) e₁, congrArg (fun t : ℤ => t*b) e₂]
  · apply mul_left_cancel₀ hdet
    linarith only [congrArg (fun t : ℤ => t*a) e₂, congrArg (fun t : ℤ => t*c) e₁]

private theorem last_sign (hp : 0 < p)
    (hD : n N * s S r - r^2 = 24*p)
    {Q : Mat} (he : (five N S r).adjugate = Qᵀ * (one N S r).adjugate * Q)
    (h₂₀ : Q 2 0 = 0) (h₂₁ : Q 2 1 = 0) {e : ℤ}
    (hs : e = 1 ∨ e = -1) (h₀₀ : Q 0 0 = e) (h₀₁ : Q 0 1 = 0)
    (h₁₀ : Q 1 0 = 0) (h₁₁ : Q 1 1 = e) : Q 2 2 = 1 ∨ Q 2 2 = -1 := by
  obtain ⟨hd₁,hd₅,_⟩ := completions hD
  have h := congrArg Matrix.det he
  rw [det_adjugate, hd₅, det_mul, det_mul, det_transpose, det_adjugate, hd₁,
      Fintype.card_fin, show (3 : ℕ) - 1 = 2 by decide] at h
  have hd : Q.det^2 = 1 := by
    apply mul_left_cancel₀ (show (2*p)^2 ≠ 0 from pow_ne_zero _ (by omega))
    linarith only [h]
  have hq : Q.det = Q 2 2 := by
    rw [det_fin_three, h₂₀, h₂₁, h₀₀, h₀₁, h₁₀, h₁₁]
    rcases hs with rfl | rfl <;> ring
  rw [hq] at hd
  have hx : (Q 2 2 - 1)*(Q 2 2 + 1) = 0 := by linarith only [hd]
  rcases mul_eq_zero.mp hx with h'|h' <;> omega

private theorem obstruct (hp : 0 < p)
    (hD : n N * s S r - r^2 = 24*p)
    {Q : Mat} (he : (five N S r).adjugate = Qᵀ * (one N S r).adjugate * Q)
    (h₂₀ : Q 2 0 = 0) (h₂₁ : Q 2 1 = 0) {e : ℤ}
    (hs : e = 1 ∨ e = -1) (h₀₀ : Q 0 0 = e) (h₀₁ : Q 0 1 = 0)
    (h₁₀ : Q 1 0 = 0) (h₁₁ : Q 1 1 = e) : False := by
  have ht := last_sign hp hD he h₂₀ h₂₁ hs h₀₀ h₀₁ h₁₀ h₁₁
  have h : 5 = e*(Q 2 2 - 12*Q 1 2) := by
    apply mul_left_cancel₀ (show 2*p ≠ 0 by omega)
    have cross := congrArg (fun G : Mat => r*G 0 2 - n N*G 1 2) he
    simp only [one, five, polar, Matrix.adjugate_fin_three, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_three, Matrix.cons_val, Matrix.of_apply,
      h₂₀,h₂₁,h₀₀,h₀₁,h₁₀,h₁₁,n] at cross
    have hd : 2*p = 48*N*S-2*S-2*N*r^2 := by
      unfold n s at hD
      linarith only [hD]
    rw [hd]
    linarith only [cross]
  rcases hs with rfl | rfl <;> omega

/-- Assuming two independent short plane vectors and trivial binary symmetry
up to sign, there is no integral isometry of the full adjugates. -/
theorem inequivalent (hp : 0 < p) (hn : 0 < n N)
    (hD : n N * s S r - r^2 = 24*p) (hshort : ShortPair N S r p)
    (hrigid : Rigid N S r) :
    ¬ ∃ Q : Mat, (five N S r).adjugate = Qᵀ * (one N S r).adjugate * Q := by
  rintro ⟨Q,he⟩
  obtain ⟨h₂₀,h₂₁⟩ := plane_preserved hp hn hD hshort he
  have hr (x y : ℤ) :
      binary N S r (Q 0 0*x+Q 0 1*y) (Q 1 0*x+Q 1 1*y) = binary N S r x y := by
    have hh := transport he x y
    simp only [h₂₀,h₂₁, zero_mul, zero_add] at hh
    rw [(common N S r x y).2, (common N S r _ _).1] at hh
    exact hh.symm
  obtain ⟨e,hs,h₀₀,h₀₁,h₁₀,h₁₁⟩ := hrigid _ _ _ _ hr
  exact obstruct hp hD he h₂₀ h₂₁ hs h₀₀ h₀₁ h₁₀ h₁₁

end GrossCrossings.Directional.Glue
