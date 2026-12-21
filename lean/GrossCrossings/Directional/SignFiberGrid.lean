import GrossCrossings.Directional.SignFiberIndependence
import GrossCrossings.Directional.SignFiberJordan
import GrossCrossings.Directional.SignFiberMaximum
import GrossCrossings.Directional.SignFiberLocal
import GrossCrossings.Directional.SignFiberPrimitive
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The vertical projection of the actual primitive input grid

The local probability, the free-sign weight and the full-invisibility
correction refer to primitive residue pairs, with the second coordinate
taken in the circle of circumference one.
-/

namespace GrossCrossings.Directional.SignFiberGrid

open Finset SignFiberIndependence SignFiberJordan SignFiberMaximum
noncomputable section

abbrev Point (n : ℕ) := ↥(primitivePairs n)

def ordinate {n : ℕ} (x : Point n) : AddCircle (1 : ℝ) :=
  ((x.val.2 : ℝ) / n : ℝ)

theorem multiple_zero {n : ℕ} (hn : 0 < n) (x : Point n) (k : ℕ) :
    k • ordinate x = 0 ↔ n ∣ k * x.val.2 := by
  have h : (n : ℝ) ≠ 0 := by positivity
  rw [ordinate, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff,
    ← Int.natCast_dvd_natCast]
  simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul, ← mul_div_assoc, eq_div_iff h]
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨j, ?_⟩
    rw [mul_comm (n : ℤ) j, Nat.cast_mul]
    exact_mod_cast hj.symm
  · rintro ⟨j,hj⟩
    refine ⟨j, ?_⟩
    rw [mul_comm]
    rw [Nat.cast_mul] at hj
    exact_mod_cast hj.symm

variable {ι : Type*}

def vertical (N : ι → ℕ) (i : ι) (x : Point (N i)) := ordinate x

theorem killed (N : ι → ℕ) (hN : ∀ i, 0 < N i) (i : ι) (x : Point (N i)) :
    N i • vertical N i x = 0 :=
  (multiple_zero (hN i) x (N i)).mpr (dvd_mul_right _ _)

theorem count_free (N : ι → ℕ) (hN : ∀ i, 0 < N i) (i : ι) :
    (freeSigns (vertical N) i).card =
      ((primitivePairs (N i)).filter (fun x => N i ∣ 2 * x.2)).card := by
  classical
  refine card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [freeSigns, mem_filter, mem_univ, true_and] at hx
    exact mem_filter.mpr ⟨x.property, (multiple_zero (hN i) x 2).mp hx⟩
  · intro x _ y _ h
    exact Subtype.ext h
  · intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    refine ⟨⟨x,hx⟩, ?_, rfl⟩
    simp only [freeSigns, mem_filter, mem_univ, true_and]
    exact (multiple_zero (hN i) ⟨x,hx⟩ 2).mpr hd

def probability (N : ι → ℕ) (i : ι) : ℝ :=
  1 / psi (N i / Nat.gcd (N i) 2)

theorem point_nonempty {n : ℕ} (hn : 0 < n) : Nonempty (Point n) := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (card_pos hn)
  exact ⟨⟨x,hx⟩⟩

theorem free_probability (N : ι → ℕ) (hN : ∀ i, 0 < N i) :
    alpha (freeSigns (vertical N)) = probability N := by
  funext i
  unfold alpha probability
  rw [count_free N hN, SignFiberPrimitive.card_eq_freeCount (hN i), Fintype.card_coe]
  exact SignFiberLocal.local_ratio (hN i)

variable [Fintype ι] [DecidableEq ι]

/-- The geometric integral times the corrected count, with the sign reversal
quotient imposed at coordinate i. This is a finite grid average, not the
probability of a simultaneous disk hit. -/
theorem grid_integral (N : ι → ℕ) (hN : ∀ i, 0 < N i)
    (hc : Pairwise (fun i j => (N i).Coprime (N j)))
    (t : AddCircle (1 : ℝ)) (ht : (2 : ℕ) • t = 0)
    (τ : ι → Bool) (i : ι) {r : ℕ} (hr : 3 < r) (x : ℝ) :
    let w := (2 : ℝ) ^ (r - 1)
    let a := probability N
    let powerMean := uniform (fun u => (fiberSize t (vertical N) τ i u : ℝ) ^ (r - 1))
    let correction := (w ^ Fintype.card ι - w ^ (Fintype.card ι - 1)) * ∏ j, a j
    SignFiberFormula.geometry r * x ^ 2 * ((powerMean + correction) / 2 ^ (Fintype.card ι - 1)) =
      6 * (r : ℝ) / (Real.pi ^ 2 * ((r : ℝ) - 3)) * x ^ 2 *
        SignFiberFormula.score univ a r := by
  let inst : ∀ j, Nonempty (Point (N j)) := fun j => point_nonempty (hN j)
  have h := corrected_score t ht (vertical N) N hc (killed N hN) τ i r
  dsimp only at h ⊢
  rw [free_probability N hN] at h
  rw [h, ← SignFiberFormula.integrated_eq, SignFiberFormula.exact_factor _ _ hr]

end
end GrossCrossings.Directional.SignFiberGrid
