import GrossCrossings.Directional.LensConeBase59

/-! # The norm and zero locus of the two-radius extension

Only the sphere-valued property of the original map is used here.
In particular, no equivariance or continuity assumption is needed.
-/

namespace GrossCrossings.Directional.LensCone59

open LensSphere31

variable {n K : ℕ} (F : S n × S n → S K)

theorem norm_cone (z : Dom n) : ‖cone F z‖ = z.1.val * z.2.1.val := by
  rw [cone, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg z.1.property.1 z.2.1.property.1),
    mem_sphere_zero_iff_norm.mp (F z.2.2).property, mul_one]

theorem cone_zero_iff (z : Dom n) :
    cone F z = 0 ↔ z.1 = 0 ∨ z.2.1 = 0 := by
  rw [← norm_eq_zero, norm_cone, mul_eq_zero]
  have he (r : unitInterval) : r.val = 0 ↔ r = 0 :=
    ⟨fun h => Subtype.ext h, fun h => by subst r; rfl⟩
  exact or_congr (he _) (he _)

/-- Both coordinates must be on their outer spheres here. -/
theorem cone_boundary (x y : S n) : cone F (1,1,x,y) ≠ 0 := by
  rw [ne_eq, cone_zero_iff]
  simp

#print axioms norm_cone
#print axioms cone_zero_iff
#print axioms cone_boundary

end GrossCrossings.Directional.LensCone59
