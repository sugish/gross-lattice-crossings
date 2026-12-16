import GrossCrossings.Directional.SmallAxisCases
import GrossCrossings.Directional.Related

/-!
# Small axes with an explicit integral isometry

Keep the change of basis when normalizing a negative cross term. Only
the left-hand block needs to satisfy the small-axis restriction.
-/
namespace GrossCrossings.Directional

variable {P : ℕ} {d k b W c v u K B T C V U : ℤ}

/-- Related version of the five-block comparison with a reduced right block. -/
theorem small_axis_reduced_related (hp : P.Prime) (hp3 : 3 < P)
    (hk : 0 < k) (hb : k ≤ b) (hw : W^2 ≤ k^2)
    (hK : 0 < K) (hB : K ≤ B) (hT : T^2 ≤ K^2) (hT0 : 0 ≤ T)
    (hd : d = 4*k*b-W^2) (hD : d = 4*K*B-T^2)
    (he : d = 3 ∨ d = 4 ∨ d = 7 ∨ d = 8 ∨ (d = 15 ∧ k = 2))
    (hm : (polar c k W b v u).det = 2*(P:ℤ)) (hn : (polar C K T B V U).det = 2*(P:ℤ)) :
    Related (polar c k W b v u) (polar C K T B V U) := by
  have h3 : ¬ 3 ∣ (P : ℤ) := by
    intro hh
    have hh' : 3 ∣ P := by exact_mod_cast hh
    rcases hp.eq_one_or_self_of_dvd 3 hh' with h|h <;> omega
  have aux {w x : ℤ} (hw' : w^2 = W^2) (hw0 : 0 ≤ w)
      (hm' : (polar c k w b x u).det = 2*(P:ℤ)) :
      Related (polar c k w b x u) (polar C K T B V U) := by
    obtain ⟨R, hR⟩ := small_axis_reduced h3 hk hb (hw'.trans_le hw) hw0 hK hB hT hT0
      (show d = 4*k*b-w^2 by rwa [hw']) hD he hm' hn
    exact ⟨R, Int.isUnit_iff.mpr (adjugate_isometry_det hp.pos hm' hn hR), hR⟩
  rcases le_or_gt 0 W with h|h
  · exact aux rfl h hm
  · obtain ⟨hdet, hf⟩ := Related.flip0 c k W b v u
    exact hf.symm.trans (aux (neg_sq W) (by omega) (hdet.trans hm))

/-- Neither cross term needs to be nonnegative. -/
theorem small_axis_signed_related (hp : P.Prime) (hp3 : 3 < P)
    (hk : 0 < k) (hb : k ≤ b) (hw : W^2 ≤ k^2)
    (hK : 0 < K) (hB : K ≤ B) (hT : T^2 ≤ K^2)
    (hd : d = 4*k*b-W^2) (hD : d = 4*K*B-T^2)
    (he : d = 3 ∨ d = 4 ∨ d = 7 ∨ d = 8 ∨ (d = 15 ∧ k = 2))
    (hm : (polar c k W b v u).det = 2*(P:ℤ)) (hn : (polar C K T B V U).det = 2*(P:ℤ)) :
    Related (polar c k W b v u) (polar C K T B V U) := by
  rcases le_or_gt 0 T with h|h
  · exact small_axis_reduced_related hp hp3 hk hb hw hK hB hT h hd hD he hm hn
  · obtain ⟨hdet, hf⟩ := Related.flip0 C K T B V U
    exact (small_axis_reduced_related hp hp3 hk hb hw hK hB ((neg_sq T).trans_le hT)
      (by omega) hd (by rwa [neg_sq]) he hm (hdet.trans hn)).trans hf

end GrossCrossings.Directional
