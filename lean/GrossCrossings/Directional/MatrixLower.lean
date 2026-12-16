import GrossCrossings.Directional.AxisThirtyOne
import GrossCrossings.Directional.AxisThirtyOneRoot
import GrossCrossings.Directional.PlaneFormClass
import GrossCrossings.Directional.PlaneLift31Small
import GrossCrossings.Directional.MatrixSpectrum

open Filter Topology

namespace GrossCrossings.Directional

/-- A single local test supplies either a lifted plane or an axis of norm 31. -/
theorem matrix_sixth_unconditional {p : ℕ} (hp : p.Prime) (hs : 1468408 ≤ p) :
    p ≤ 6 * matrixMaximum p := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  by_cases he : legendreSym 31 (-6 * (p : ℤ)) = 1
  · obtain ⟨t, ht⟩ := reduced23_exists hp (by omega)
    exact matrix_sixth hp (by omega) (planeSupply_of_reduced31_small hs he ht)
  · obtain ⟨c,t,h1,h2,hc⟩ := thirty_one_root hp (by omega) he
    have h := via_thirty_one hp (by omega) ⟨h1,h2⟩ hc ((matrix_cover hp (by omega)).covers hp.pos)
    have := sq_nonneg t
    omega

/-- The full spectrum now follows without any class-number assumption. -/
theorem matrix_spectrum_unconditional : FullMatrixSpectrum := by
  have lower : ∃ N : ℕ, ∀ p ≥ N, p.Prime → p ≤ 6 * matrixMaximum p :=
    ⟨1468408, fun _ hs hp => matrix_sixth_unconditional hp hs⟩
  have bands : ∀ D, AxisPrime D → AxisBand matrixMaximum D := by
    intro D hd
    refine ⟨150,10*D^3,?_⟩
    intro p hp hp' hc
    let : Fact p.Prime := ⟨hp'⟩
    have he := (matrix_progression hd hc hp).2
    omega
  obtain ⟨hl,hmany⟩ := limits_of_bands lower bands
  have approx : SlopeApprox (primeRatio matrixMaximum) := by
    apply approximate_bands
    refine ⟨1468408,?_⟩
    intro p hs hp
    let : Fact p.Prime := ⟨hp⟩
    have lo := matrix_sixth_unconditional hp hs
    exact (matrix_refined (p := p) (by omega) (by omega)).band lo
  have real_lower : ∃ T : ℕ, ∀ p ≥ T, p.Prime → (1/6 : ℝ) ≤ primeRatio matrixMaximum p := by
    refine ⟨1468408, ?_⟩
    intro p hp h
    rw [primeRatio, div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr h.pos), one_mul, mul_comm]
    exact_mod_cast matrix_sixth_unconditional h hp
  obtain ⟨hc,hacc⟩ := spectrum_shape approx real_lower hmany
  exact ⟨hl, hmany.mono (fun _ hx => hx.2), hc, fun _ ht => spectrum_tail approx ht,
    fun _ hx hx' => spectrum_slope approx hx' hx, hacc⟩

theorem matrix_liminf :
    liminf (primeRatio matrixMaximum) throughPrimes = 1/6 :=
  matrix_spectrum_unconditional.1

end GrossCrossings.Directional
