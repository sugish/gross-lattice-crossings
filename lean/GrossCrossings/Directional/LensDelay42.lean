import GrossCrossings.Directional.LensNormalize39

/-! # Normalized paths with variable speed

A path that meets zero is stopped at its initial unit vector. Where the
speed is one, every unit value of the original path is preserved.
-/

noncomputable section

namespace GrossCrossings.Directional.LensDelay42

open LensSphere31 LensNormalize39

variable {X : Type} {k : ℕ}

def delay (F : X × unitInterval → E k × ℝ) (v : X → unitInterval)
    (z : X × unitInterval) : E k × ℝ :=
  normalize (F (z.1, v z.1 * z.2))

variable {F : X × unitInterval → E k × ℝ} {v : X → unitInterval}

theorem delayed_ne_zero (h0 : ∀ x, normSq (F (x, 0)) = 1)
    (hz : ∀ x t, F (x, t) = 0 → v x = 0) (z : X × unitInterval) :
    F (z.1, v z.1 * z.2) ≠ 0 := by
  intro h
  have hv := hz z.1 _ h
  rw [hv, zero_mul] at h
  have hu := h0 z.1
  rw [h] at hu
  simp [normSq] at hu

theorem continuous_delay [TopologicalSpace X] (hc : Continuous F) (hv : Continuous v)
    (h0 : ∀ x, normSq (F (x, 0)) = 1) (hz : ∀ x t, F (x, t) = 0 → v x = 0) :
    Continuous (delay F v) :=
  continuous_normalize
    (hc.comp (continuous_fst.prodMk ((hv.comp continuous_fst).mul continuous_snd)))
    (delayed_ne_zero h0 hz)

theorem unit_delay (h0 : ∀ x, normSq (F (x, 0)) = 1)
    (hz : ∀ x t, F (x, t) = 0 → v x = 0) (z : X × unitInterval) :
    normSq (delay F v z) = 1 :=
  normSq_normalize (delayed_ne_zero h0 hz z)

theorem delay_zero (h0 : ∀ x, normSq (F (x, 0)) = 1) (v : X → unitInterval) (x : X) :
    delay F v (x, 0) = F (x, 0) := by
  simp only [delay, mul_zero, normalize_of_unit (h0 x)]

theorem delay_eq {x : X} {t : unitInterval} (h1 : v x = 1) (h : normSq (F (x, t)) = 1) :
    delay F v (x, t) = F (x, t) := by
  simp only [delay, h1, one_mul, normalize_of_unit h]

#print axioms continuous_delay
#print axioms unit_delay
#print axioms delay_zero
#print axioms delay_eq

end GrossCrossings.Directional.LensDelay42
