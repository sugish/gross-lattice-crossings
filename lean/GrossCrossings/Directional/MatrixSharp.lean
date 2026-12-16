import GrossCrossings.Directional.MatrixSpectrum
import GrossCrossings.Directional.PlaneBridge
import GrossCrossings.Directional.SharpResidue

/-!
# Endpoints for the matrix maximum

The upper endpoint and the additive correction are unconditional.
Only the last two theorems take an external least-prime estimate.
-/

open Filter
namespace GrossCrossings.Directional

variable {p : ℕ}

/-- The precise integer upper bound on the actual maximum. -/
theorem matrix_sharp (hp : p.Prime) (hg : 138240 ≤ p) :
    23 * matrixMaximum p ≤ 8*p + 121 := by
  by_cases hb : 0 < matrixMaximum p
  · exact (matrix_centered hp hg hb).sharp_upper hp hg (saturatedExtension p)
      (short_basis_rigidity hp) (matrix_half hp hg)
  omega

/-- The correction at or above the line is exactly a small square. -/
theorem matrix_square (hp : p.Prime) (hg : 138240 ≤ p) (hl : 8*p ≤ 23*matrixMaximum p) :
    ∃ t : ℤ, 1 ≤ t ∧ t ≤ 11 ∧ 23*(matrixMaximum p : ℤ) = 8*(p:ℤ) + t^2 := by
  have hc := matrix_centered hp hg (by omega)
  exact (hc.sharp_residue hp hg (saturatedExtension p) (short_basis_rigidity hp)
    (matrix_half hp hg) ((matrix_cover hp hg).covers hp.pos)).resolve_left (by omega)

/-- A legal root determines the maximum, including the lower order term. -/
theorem matrix_at_root (hp : p.Prime) (hg : 138240 ≤ p)
    {t : ℤ} (ht : 1 ≤ t ∧ t ≤ 11) (hr : 23 ∣ 8*(p:ℤ)+t^2) :
    23*(matrixMaximum p : ℤ) = 8*(p:ℤ)+t^2 := by
  have cov := (matrix_cover hp hg).covers hp.pos
  have hlow := via_twenty_three_root hp (by omega) ht hr cov
  have hh : 0 ≤ t^2 := sq_nonneg _
  have hc := matrix_centered hp hg (by omega)
  exact hc.sharp_at_root hp hg (saturatedExtension p) (short_basis_rigidity hp)
    (matrix_half hp hg) cov ht hr

/-- The floor adds a second equality class, with correction 100. -/
theorem matrix_rounded (hp : p.Prime) (hg : 138240 ≤ p) :
    matrixMaximum p = (8*p+121)/23 ↔ p%23 = 5 ∨ p%23 = 22 := by
  constructor
  · intro h
    obtain ⟨t,ht,hu,he⟩ := matrix_square hp hg (by omega)
    have hlo : 10 ≤ t := by
      by_contra! hn
      have ht' : t^2 ≤ 81 := by nlinarith
      omega
    rcases (show t = 10 ∨ t = 11 by omega) with rfl | rfl <;> norm_num at he <;> omega
  · rintro (h|h)
    · have he := matrix_at_root hp hg (t := 11) (by decide) (by norm_num; omega)
      norm_num at he
      omega
    · have he := matrix_at_root hp hg (t := 10) (by decide) (by norm_num; omega)
      norm_num at he
      omega

theorem matrix_limsup : limsup (primeRatio matrixMaximum) throughPrimes = 8/23 :=
  limsup_eight ⟨138240,fun _ hg hp => matrix_sharp hp hg⟩
    ⟨138240,fun _ hg hp hr =>
      via_twenty_three hp (by omega) hr ((matrix_cover hp hg).covers hp.pos)⟩

theorem matrix_correction :
    limsup (fun q : ℕ => 23*(matrixMaximum q:ℤ)-8*(q:ℤ)) throughPrimes = 121 :=
  limsup_eight_correction ⟨138240,fun _ hg hp => matrix_sharp hp hg⟩
    ⟨138240,fun _ hg hp hr =>
      via_twenty_three hp (by omega) hr ((matrix_cover hp hg).covers hp.pos)⟩

/-- An explicit threshold given the least-prime inequality. -/
theorem matrix_sixth_of_coset (h : LeastPrimeInCoset) (hp : p.Prime)
    (hg : 10^18 ≤ 24*p) : p ≤ 6*matrixMaximum p :=
  matrix_sixth hp (by omega) (planeSupply_of_LLS_of_size h hp hg)

/-- A second arithmetic input route to the full spectrum. -/
theorem matrix_spectrum_of_coset (h : LeastPrimeInCoset) : FullMatrixSpectrum :=
  matrix_spectrum (eventually_inf_principal.mpr (planeSupply_eventually_of_LLS h))

end GrossCrossings.Directional
