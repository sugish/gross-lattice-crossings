import GrossCrossings.Directional.LensCluster46Digit

/-! # Exact factorization and the digit central limit theorem

The quotient-remainder bijection gives a direct count of every block of
digits. The power limit then uses the one-dimensional characteristic
function argument of the central limit theorem in Mathlib.
-/

noncomputable section
namespace GrossCrossings.Directional.LensCluster46

open Finset MeasureTheory ProbabilityTheory Filter Topology

variable {p h : ℕ}

def normalized (p h : ℕ) (x : ℝ) :=
  (x - h/2) / Real.sqrt ((h:ℝ)*(p+1) / (12*(p-1)))

theorem normalized_eq (p h : ℕ) (x : ℝ) :
    normalized p h x = (Real.sqrt h)⁻¹ * ((x-h/2) / scale p) := by
  rw [normalized, mul_div_assoc, Real.sqrt_mul (Nat.cast_nonneg h)]
  unfold scale
  ring

theorem wave_add (t x y : ℝ) : wave t (x+y) = wave t x * wave t y := by
  unfold wave
  rw [mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem sum_blocks (hp : p.Prime) (h : ℕ) (f : ℕ → ℂ) :
    (∑ k ∈ range (p^(h+1)), f k) =
      ∑ i ∈ range (p^h), ∑ j ∈ range p, f (j+p*i) := by
  rw [← sum_product']
  symm
  refine sum_bij' (fun ij _ => ij.2 + p*ij.1) (fun k _ => (k/p,k%p)) ?_ ?_ ?_ ?_ ?_
  · intro ij hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    have hs := Nat.mul_le_mul_left p (Nat.succ_le_iff.mpr (mem_range.mp hi))
    rw [Nat.mul_succ] at hs
    rw [mem_range, pow_succ']
    have := mem_range.mp hj
    omega
  · intro k hk
    rw [mem_range, pow_succ] at hk
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr hk),
      mem_range.mpr (Nat.mod_lt _ hp.pos)⟩
  · intro ij hij
    have hj := mem_range.mp (mem_product.mp hij).2
    rw [Nat.add_mul_div_left _ _ hp.pos, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj,
      Nat.div_eq_of_lt hj, Nat.zero_add]
  · intro k _
    exact Nat.mod_add_div _ _
  · intro ij _
    rfl

def row (p h j : ℕ) := ((mass p j:ℝ)/((p:ℝ)-1) - h/2) / scale p

theorem row_step (hp : p.Prime) (h i : ℕ) {j : ℕ} (hj : j < p) :
    row p (h+1) (j+p*i) = row p h i + digit p j := by
  unfold row digit
  rw [mass_step hp.one_lt, Nat.add_mul_div_left _ _ hp.pos, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj, Nat.zero_add, Nat.cast_add, Nat.cast_succ]
  ring

theorem fourier_row (hp : p.Prime) (h : ℕ) (t : ℝ) :
    fourier (p^h) (row p h) t = (fourier p (digit p) t)^h := by
  induction h with
  | zero => simp [fourier, row, wave]
  | succ h ih =>
    have he : (∑ j ∈ range (p^(h+1)), wave t (row p (h+1) j)) =
        (∑ i ∈ range (p^h), wave t (row p h i)) * ∑ j ∈ range p, wave t (digit p j) := by
      rw [sum_blocks hp, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [row_step hp h i (mem_range.mp hj), wave_add]
    rw [pow_succ (fourier _ _ _), ← ih]
    unfold fourier
    rw [he, pow_succ p, Nat.cast_mul, div_mul_div_comm]

def digitSample (p h j : ℕ) := normalized p h (digitValue p h j)

theorem fourier_digitSample (hp : p.Prime) (h : ℕ) (t : ℝ) :
    fourier (p^h) (digitSample p h) t =
      (fourier p (digit p) ((Real.sqrt h)⁻¹ * t))^h := by
  rw [← fourier_row hp h]
  have he (j : ℕ) : wave t (digitSample p h j) =
      wave ((Real.sqrt h)⁻¹*t) (row p h (residue p h j)) := by
    rw [digitSample, normalized_eq, digitValue, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    unfold wave row
    rw [mul_left_comm t, ← mul_assoc]
  unfold fourier
  simp_rw [he]
  have hs := sum_image (f := fun x => wave ((Real.sqrt h)⁻¹*t) (row p h x)) (residue_inj hp h)
  rw [residue_image hp h] at hs
  rw [hs]

theorem digit_char_limit (hp : p.Prime) (t : ℝ) :
    Tendsto (fun h : ℕ => fourier (p^h) (digitSample p h) t) atTop
      (𝓝 (Complex.exp (-(t:ℂ)^2/2))) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨h₀,h₁⟩ := digit_moments hp
  have hc := tendsto_charFun_inv_sqrt_mul_pow (X := fun j : Fin p => digit p j.val)
    (P := uniform p) (measurable_of_finite _).aemeasurable h₀ h₁ t
  simp_rw [fourier_digitSample hp]
  simpa only [char_uniform] using hc

#print axioms digit_char_limit

end GrossCrossings.Directional.LensCluster46
