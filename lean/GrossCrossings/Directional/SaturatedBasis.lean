import GrossCrossings.Directional.AxisWitnessBridge

/-!
# Completing a saturated pair of integer vectors

The first column is primitive. A common divisor of the three minors
then makes the second column a scalar multiple of the first modulo
that divisor. If this is impossible, Bézout gives the third column.
-/

open Matrix

namespace GrossCrossings.Directional.WitnessBridge

private theorem bezout_three {a b c : ℤ}
    (h : Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) = 1) :
    ∃ A B C : ℤ, a*A + b*B + c*C = 1 := by
  let d : ℤ := Int.gcd b c
  have hd : Int.gcd a d = 1 := by
    simpa only [d, Int.gcd_def, Int.natAbs_natCast] using h
  refine ⟨a.gcdA d, b.gcdA c * a.gcdB d, b.gcdB c * a.gcdB d, ?_⟩
  calc
    _ = a * a.gcdA d + (b*b.gcdA c + c*b.gcdB c) * a.gcdB d := by ring
    _ = a * a.gcdA d + d * a.gcdB d := by rw [← Int.gcd_eq_gcd_ab]
    _ = 1 := by rw [← Int.gcd_eq_gcd_ab, hd]; rfl

private theorem divisor_of_not_primitive {x y z : ℤ}
    (h : Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) ≠ 1) :
    ∃ m : ℤ, 2 ≤ m ∧ m ∣ x ∧ m ∣ y ∧ m ∣ z := by
  let g := Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs)
  change g ≠ 1 at h
  obtain ⟨m,hm,hd⟩ : ∃ m : ℕ, 2 ≤ m ∧ m ∣ g := by
    by_cases hz : g = 0
    · exact ⟨2, le_rfl, by rw [hz]; exact dvd_zero _⟩
    · exact ⟨g, by omega, dvd_refl _⟩
  have h' := hd.trans (Nat.gcd_dvd_right x.natAbs (Nat.gcd y.natAbs z.natAbs))
  exact ⟨m, by omega, Int.natCast_dvd.mpr (hd.trans (Nat.gcd_dvd_left ..)),
    Int.natCast_dvd.mpr (h'.trans (Nat.gcd_dvd_left ..)),
    Int.natCast_dvd.mpr (h'.trans (Nat.gcd_dvd_right ..))⟩

/-- The signed minors of a pair primitive modulo its first column
form a primitive integer vector. This also rules out rank one. -/
theorem saturated_minors {v w : Point} (hv : sixPrimitive v) (hs : ¬ defect v w) :
    sixPrimitive (v.2.1*w.2.2 - v.2.2*w.2.1, v.2.2*w.1 - v.1*w.2.2,
      v.1*w.2.1 - v.2.1*w.1) := by
  obtain ⟨A,B,C,hv'⟩ := bezout_three (a:=v.1) (b:=v.2.1) (c:=v.2.2) hv
  by_contra h
  obtain ⟨m,hm,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ :=
    divisor_of_not_primitive (x:=v.2.1*w.2.2 - v.2.2*w.2.1)
      (y:=v.2.2*w.1 - v.1*w.2.2) (z:=v.1*w.2.1 - v.2.1*w.1) h
  apply hs
  refine ⟨m, w.1*A + w.2.1*B + w.2.2*C, (C*y-B*z,A*z-C*x,B*x-A*y), hm, ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linarith only [congrArg (fun n : ℤ => n*w.1) hv',
      congrArg (fun n : ℤ => n*C) hy, congrArg (fun n : ℤ => n*B) hz]
  · linarith only [congrArg (fun n : ℤ => n*w.2.1) hv',
      congrArg (fun n : ℤ => n*A) hz, congrArg (fun n : ℤ => n*C) hx]
  · linarith only [congrArg (fun n : ℤ => n*w.2.2) hv',
      congrArg (fun n : ℤ => n*B) hx, congrArg (fun n : ℤ => n*A) hy]

/-- Every such ordered pair admits a third column of determinant one. -/
theorem saturated_basis {v w : Point} (hv : sixPrimitive v) (hs : ¬ defect v w) :
    ∃ u : Point, (!![v.1,w.1,u.1; v.2.1,w.2.1,u.2.1; v.2.2,w.2.2,u.2.2] : Mat).det = 1 := by
  obtain ⟨A,B,C,h⟩ :=
    bezout_three (a:=v.2.1*w.2.2 - v.2.2*w.2.1)
      (b:=v.2.2*w.1 - v.1*w.2.2) (c:=v.1*w.2.1 - v.2.1*w.1)
      (saturated_minors hv hs)
  refine ⟨(A,B,C), ?_⟩
  simp only [det_fin_three, Matrix.cons_val, Matrix.of_apply]
  linarith only [h]

end GrossCrossings.Directional.WitnessBridge
