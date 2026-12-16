import GrossCrossings.Directional.GrossLatticeBridge
import GrossCrossings.Directional.OrderRealization
import GrossCrossings.Directional.MatrixLower

/-! The lower limit and the cluster set for intrinsic Gross shell counts. -/

open Filter Topology
namespace GrossCrossings.Directional.GrossBridge

theorem gross_eq_matrix {p : ℕ} (hp : 0 < p) : grossMaximum p = matrixMaximum p :=
  maximum_eq hp (fun _ hm => realize hp hm)

theorem gross_sixth {p : ℕ} (hp : p.Prime) (hs : 1468408 ≤ p) :
    p < 6 * grossMaximum p := by
  rw [gross_eq_matrix hp.pos]
  refine lt_of_le_of_ne (matrix_sixth_unconditional hp hs) ?_
  intro h
  have h2 : 2 ∣ p := ⟨3 * matrixMaximum p, by omega⟩
  rcases (Nat.dvd_prime hp).mp h2 with h | h <;> omega

theorem gross_spectrum_unconditional : SpectrumStatement grossMaximum := by
  apply transfer_spectrum _ matrix_spectrum_unconditional
  refine eventually_inf_principal.mpr (Eventually.of_forall ?_)
  exact fun q hq => gross_eq_matrix (Nat.Prime.pos hq)

theorem gross_liminf :
    liminf (primeRatio grossMaximum) throughPrimes = 1/6 :=
  gross_spectrum_unconditional.1

end GrossCrossings.Directional.GrossBridge
