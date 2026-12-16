import GrossCrossings.Directional.Limits
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Representation counts under integral changes of basis

An integral isometry between two adjugates of the same nonzero
determinant is automatically unimodular. The induced bijection preserves
the gcd of the three coordinates, so counts of primitive vectors agree
without any independent assumption about their cardinalities.
-/

open Matrix
namespace GrossCrossings.Directional

/-- Equal nonzero determinants rule out a proper isometric sublattice. -/
theorem adjugate_isometry_det {p : ℕ} {M N Q : Mat} (hp : 0 < p)
    (hM : M.det = 2*(p : ℤ)) (hN : N.det = 2*(p : ℤ))
    (he : N.adjugate = Qᵀ * M.adjugate * Q) : Q.det = 1 ∨ Q.det = -1 := by
  have h := congrArg Matrix.det he
  rw [det_adjugate, hN, det_mul, det_mul, det_transpose, det_adjugate, hM,
      Fintype.card_fin, show (3 : ℕ) - 1 = 2 by decide] at h
  have hd : Q.det ^ 2 = 1 := by
    apply mul_left_cancel₀ (show (2*(p : ℤ))^2 ≠ 0 from pow_ne_zero _ (by omega))
    linarith only [h]
  have hx : (Q.det - 1)*(Q.det + 1) = 0 := by linarith only [hd]
  rcases mul_eq_zero.mp hx with h' | h' <;> omega

namespace CountTransport

abbrev Triple := ℤ × ℤ × ℤ

def coords (v : Triple) : Fin 3 → ℤ := ![v.1, v.2.1, v.2.2]

def act (Q : Mat) (v : Triple) : Triple :=
  let f := Q *ᵥ coords v
  (f 0, f 1, f 2)

theorem coords_act (Q : Mat) (v : Triple) : coords (act Q v) = Q *ᵥ coords v := by
  funext i
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl <;> rfl

theorem act_cancel {R Q : Mat} (he : R * Q = 1) (v : Triple) : act R (act Q v) = v := by
  have hh : R *ᵥ coords (act Q v) = coords v := by
    rw [coords_act, Matrix.mulVec_mulVec, he, Matrix.one_mulVec]
  exact Prod.ext (congrFun hh 0) (Prod.ext (congrFun hh 1) (congrFun hh 2))

def content (v : Triple) : ℕ := Nat.gcd v.1.natAbs (Nat.gcd v.2.1.natAbs v.2.2.natAbs)

/-- An integral matrix preserves every common divisor of the coordinates. -/
theorem content_dvd (Q : Mat) (v : Triple) : content v ∣ content (act Q v) := by
  have ha : (content v : ℤ) ∣ v.1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left ..)
  have hbc : content v ∣ Nat.gcd v.2.1.natAbs v.2.2.natAbs := Nat.gcd_dvd_right ..
  have hb : (content v : ℤ) ∣ v.2.1 := Int.natCast_dvd.mpr (hbc.trans (Nat.gcd_dvd_left ..))
  have hc : (content v : ℤ) ∣ v.2.2 := Int.natCast_dvd.mpr (hbc.trans (Nat.gcd_dvd_right ..))
  have hq (i : Fin 3) : (content v : ℤ) ∣ (Q *ᵥ coords v) i := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, coords, Matrix.cons_val]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _))
      (dvd_mul_of_dvd_right hc _)
  exact Nat.dvd_gcd (Int.natCast_dvd.mp (hq 0))
    (Nat.dvd_gcd (Int.natCast_dvd.mp (hq 1)) (Int.natCast_dvd.mp (hq 2)))

theorem primitive_act {R Q : Mat} (he : R * Q = 1) (v : Triple) :
    sixPrimitive (act Q v) ↔ sixPrimitive v := by
  have h := content_dvd R (act Q v)
  rw [act_cancel he] at h
  change content (act Q v) = 1 ↔ content v = 1
  rw [Nat.dvd_antisymm h (content_dvd Q v)]

theorem value_dot (G : Mat) (v : Triple) :
    Glue.value G v.1 v.2.1 v.2.2 = coords v ⬝ᵥ (G *ᵥ coords v) := by
  simp only [Glue.value, Matrix.mulVec, dotProduct, Fin.sum_univ_three, coords, Matrix.cons_val]

theorem value_act (G Q : Mat) (v : Triple) :
    Glue.value G (act Q v).1 (act Q v).2.1 (act Q v).2.2 =
    Glue.value (Qᵀ * G * Q) v.1 v.2.1 v.2.2 := by
  rw [value_dot, value_dot, coords_act, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

end CountTransport

open CountTransport

/-- Bijection of the signed primitive shells, with no finiteness assumption. -/
theorem count_eq_of_isometry {M N Q : Mat} (hu : IsUnit Q.det)
    (he : N.adjugate = Qᵀ * M.adjugate * Q) : count M = count N := by
  have hq := Matrix.nonsing_inv_mul Q hu
  have hr := Matrix.mul_nonsing_inv Q hu
  have preserves (v : Triple) (m : ℤ) :
      (sixPrimitive (act Q v) ∧
        Glue.value M.adjugate (act Q v).1 (act Q v).2.1 (act Q v).2.2 = m) ↔
      (sixPrimitive v ∧ Glue.value N.adjugate v.1 v.2.1 v.2.2 = m) := by
    rw [primitive_act hq, value_act, he]
  funext m
  symm
  unfold count
  apply Set.ncard_congr (fun a _ => act Q a)
  · exact fun a ha => (preserves a m).mpr ha
  · intro a b _ _ h
    have e := congrArg (act Q⁻¹) h
    rwa [act_cancel hq, act_cancel hq] at e
  · intro b hb
    refine ⟨act Q⁻¹ b, (preserves _ m).mp ?_, act_cancel hr _⟩
    rw [act_cancel hr]
    exact hb

/-- The classification input without a separate equality of counts. -/
def WeakCovers (p B : ℕ) : Prop :=
  ∀ M N : Mat, Admissible p M → Admissible p N →
    (∃ Q : Mat, N.adjugate = Qᵀ * M.adjugate * Q) ∨
    ∃ m : ℤ, 0 < m ∧ m ≤ (B : ℤ) ∧ count N m < count M m

theorem WeakCovers.covers {p B : ℕ} (h : WeakCovers p B) (hp : 0 < p) : Covers p B := by
  intro M N hm hn
  rcases h M N hm hn with ⟨Q, he⟩ | hx
  · have hu := Int.isUnit_iff.mpr (adjugate_isometry_det hp hm.1 hn.1 he)
    exact Or.inl ⟨⟨Q, he⟩, count_eq_of_isometry hu he⟩
  · exact Or.inr hx

theorem weakCovers_iff {p B : ℕ} (hp : 0 < p) : WeakCovers p B ↔ Covers p B := by
  refine ⟨fun h => h.covers hp, ?_⟩
  intro h M N hm hn
  exact (h M N hm hn).imp_left And.left

end GrossCrossings.Directional
