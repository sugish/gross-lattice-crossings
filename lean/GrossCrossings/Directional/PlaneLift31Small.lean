import GrossCrossings.Directional.PlaneLift31

/-!
# A second reduction lowers the size threshold

After lifting, it is enough for the leading coefficient A to satisfy
192 ≤ A and 192 A ≤ 24 p. If the centered last coefficient E is smaller,
then A E ≥ 24 p still gives E ≥ 192 and the same conditions hold for E.
The lift at 31 therefore works from 8 · 191 · 31² = 1 468 408.
-/

namespace GrossCrossings.Directional

/-- The first coefficient may exceed the square root of the determinant.
Center and rotate while preserving both lower bounds. -/
theorem planeSupply_of_first_range {p : ℕ} {a b c x y : ℤ}
    (ha : 192 ≤ a) (hs : 192*a ≤ 24*(p:ℤ))
    (hd : a*c-b^2=24*(p:ℤ)) (hx : binaryNorm a b c x y % 24 = 23) :
    PlaneSupply p := by
  have ha0 : 0 < a := by omega
  obtain ⟨z,hl,hr⟩ := axis_center ha0 b
  let e := a*z^2+2*b*z+c
  let j := a*z+b
  have h : a*e-j^2=24*(p:ℤ) := by
    unfold e j
    linear_combination hd
  have hval : binaryNorm a j e (x-z*y) y = binaryNorm a b c x y := by
    unfold binaryNorm e j
    ring
  by_cases hle : a ≤ e
  · refine ⟨a,j,e,?_,hle,ha,h,x-z*y,y,by rwa [hval]⟩
    unfold j
    rw [abs_eq_max_neg]
    omega
  have he : 192 ≤ e := by
    apply le_of_mul_le_mul_left _ ha0
    linarith only [hs,h,sq_nonneg j]
  have hrot : binaryNorm e (-j) a y (-(x-z*y)) = binaryNorm a j e (x-z*y) y := by
    unfold binaryNorm
    ring
  exact planeSupply_of_first_range (p:=p) he (by omega)
    (show e*a-(-j)^2=24*(p:ℤ) by linarith)
    (x:=y) (y:=-(x-z*y)) (by rwa [hrot,hval])
termination_by a.toNat
decreasing_by omega

/-- Positive sign at 31. The original minimum may be any positive integer. -/
theorem planeSupply_of_reduced31_small {p : ℕ} [Fact (Nat.Prime 31)]
    (hs : 1468408 ≤ p) (he : legendreSym 31 (-6 * (p : ℤ)) = 1)
    {t : ℤ × ℤ × ℤ} (ht : Reduced23 p t) : PlaneSupply p := by
  obtain ⟨a,b,c⟩ := t
  obtain ⟨ha,hr,hac,hd,x,y,hxy⟩ := ht
  dsimp only at ha hr hac hd hxy
  by_cases hbig : 192 ≤ a
  · exact ⟨a,b,c,hr,hac,hbig,hd,x,y,hxy⟩
  obtain ⟨z,d,hz⟩ := square_root31 hd he
  have hD : (961*a)*d-(b+a*z)^2 = 24*(p:ℤ) := by
    linarith only [hd, congrArg (fun v => a*v) hz]
  have hv : binaryNorm (961*a) (b+a*z) d (x-z*y) (961*y) =
      961 * binaryNorm a b c x y := by
    unfold binaryNorm
    linarith only [congrArg (fun v => v*y^2) hz]
  apply planeSupply_of_first_range (x:=x-z*y) (y:=961*y) (by omega) (by omega) hD
  rw [hv]
  omega

end GrossCrossings.Directional
