import GrossCrossings.Directional.LensPlanner52

/-! # Two radial parameters on the lifted axial map

The product of radii extends the given map on the corner to a map
into the ambient complex space. It vanishes whenever either radius
is zero, so no angular choice at a cone vertex affects its value.
-/

noncomputable section

namespace GrossCrossings.Directional.LensCone59

open LensSphere31

abbrev Dom (n : ℕ) := unitInterval × unitInterval × S n × S n

variable {n K : ℕ}

def cone (F : S n × S n → S K) (z : Dom n) : E K :=
  (z.1.val * z.2.1.val) • (F z.2.2).val

theorem continuous_cone {F : S n × S n → S K} (hF : Continuous F) : Continuous (cone F) := by
  have hr : Continuous (fun z : Dom n => z.1.val) := continuous_subtype_val.comp continuous_fst
  have hs : Continuous (fun z : Dom n => z.2.1.val) :=
    continuous_subtype_val.comp continuous_snd.fst
  exact (hr.mul hs).smul (continuous_subtype_val.comp (hF.comp continuous_snd.snd))

theorem cone_one (F : S n × S n → S K) (x y : S n) :
    cone F (1,1,x,y) = (F (x,y)).val := by
  change ((1 : ℝ) * 1) • (F (x,y)).val = _
  rw [one_mul, one_smul]

theorem cone_zero_left (F : S n × S n → S K) (s : unitInterval) (x y : S n) :
    cone F (0,s,x,y) = 0 := by
  change ((0 : ℝ) * s.val) • (F (x,y)).val = _
  rw [zero_mul, zero_smul]

theorem cone_zero_right (F : S n × S n → S K) (r : unitInterval) (x y : S n) :
    cone F (r,0,x,y) = 0 := by
  change (r.val * (0 : ℝ)) • (F (x,y)).val = _
  rw [mul_zero, zero_smul]

#print axioms continuous_cone
#print axioms cone_one
#print axioms cone_zero_left
#print axioms cone_zero_right

end GrossCrossings.Directional.LensCone59
