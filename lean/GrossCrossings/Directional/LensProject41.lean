import GrossCrossings.Directional.LensNormalize39

/-! A stereographic path from the north pole.
The vanishing of the radius only matters at the final time. At that time a
nonzero vector over radius zero projects to the south pole. -/

noncomputable section

namespace GrossCrossings.Directional.LensProject41

open LensSphere31 LensNormalize39

variable {n : ℕ} {c : E n} {ρ : ℝ}

def d (ρ : ℝ) (t : unitInterval) : ℝ := 1 - t.val + t.val * ρ

def v (c : E n) (t : unitInterval) : E n := t.val • c

def D (c : E n) (ρ : ℝ) (t : unitInterval) : ℝ :=
  d ρ t ^ 2 + normSq (v c t, 0)

def H (c : E n) (ρ : ℝ) (t : unitInterval) : E n × ℝ :=
  ((2 * d ρ t / D c ρ t) • v c t, (d ρ t ^ 2 - normSq (v c t, 0)) / D c ρ t)

theorem d_zero_iff (hr : 0 ≤ ρ) (t : unitInterval) :
    d ρ t = 0 ↔ t = 1 ∧ ρ = 0 := by
  constructor
  · intro h
    unfold d at h
    have ht : t = 1 := Subtype.ext (show t.val = 1 by
      linarith [t.property.2, mul_nonneg t.property.1 hr])
    exact ⟨ht, by simpa [ht] using h⟩
  · rintro ⟨rfl, rfl⟩
    simp [d]

theorem D_pos (hr : 0 ≤ ρ) (hn : ρ = 0 → c ≠ 0) (t : unitInterval) :
    0 < D c ρ t := by
  by_cases hd : d ρ t = 0
  · obtain ⟨rfl, rfl⟩ := (d_zero_iff hr t).mp hd
    have hp : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hn rfl))
    simpa [D, d, normSq, v] using hp
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hd)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem normSq_H (hr : 0 ≤ ρ) (hn : ρ = 0 → c ≠ 0) (t : unitInterval) :
    normSq (H c ρ t) = 1 := by
  have hD := (D_pos hr hn t).ne'
  simp only [H, normSq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
    div_mul_eq_mul_div, ← add_div]
  rw [div_eq_iff (pow_ne_zero _ hD)]
  simp only [D, normSq]
  ring

theorem H_zero (c : E n) (ρ : ℝ) : H c ρ 0 = (0, 1) := by
  simp [H, D, d, v, normSq]

theorem H_one (hc : c ≠ 0) : H c 0 1 = (0, -1) := by
  have hp := (sq_pos_of_pos (norm_pos_iff.mpr hc)).ne'
  simp [H, D, d, v, normSq, hp]

theorem H_south_iff (hr : 0 ≤ ρ) (hn : ρ = 0 → c ≠ 0) (t : unitInterval) :
    H c ρ t = (0, -1) ↔ t = 1 ∧ ρ = 0 := by
  constructor
  · intro h
    have he := congrArg Prod.snd h
    change (d ρ t ^ 2 - normSq (v c t, 0)) / D c ρ t = -1 at he
    rw [div_eq_iff (D_pos hr hn t).ne', D] at he
    apply (d_zero_iff hr t).mp
    nlinarith
  · rintro ⟨rfl, rfl⟩
    exact H_one (hn rfl)

theorem H_smul {u : ℂ} (hu : ‖u‖ = 1) (c : E n) (ρ : ℝ) (t : unitInterval) :
    H (u • c) ρ t = (u • (H c ρ t).1, (H c ρ t).2) := by
  have hv : v (u • c) t = u • v c t := smul_comm (t.val : ℝ) u c
  have he : normSq (v (u • c) t, 0) = normSq (v c t, 0) := by
    simp [hv, normSq, norm_smul, hu]
  simp only [H, D, he]
  rw [hv]
  exact Prod.ext (smul_comm _ _ _) rfl

variable {X : Type*} [TopologicalSpace X]

theorem continuous_H {c : X → E n} {ρ : X → ℝ} {t : X → unitInterval}
    (hc : Continuous c) (hr : Continuous ρ) (ht : Continuous t)
    (hp : ∀ x, 0 ≤ ρ x) (hn : ∀ x, ρ x = 0 → c x ≠ 0) :
    Continuous (fun x => H (c x) (ρ x) (t x)) := by
  have hu := continuous_subtype_val.comp ht
  have hd : Continuous (fun x => d (ρ x) (t x)) :=
    (continuous_const.sub hu).add (hu.mul hr)
  have hv : Continuous (fun x => v (c x) (t x)) := hu.smul hc
  have hs : Continuous (fun x => normSq (v (c x) (t x), 0)) :=
    continuous_normSq.comp (hv.prodMk continuous_const)
  have hD : Continuous (fun x => D (c x) (ρ x) (t x)) := (hd.pow 2).add hs
  have he (x : X) : D (c x) (ρ x) (t x) ≠ 0 := (D_pos (hp x) (hn x) (t x)).ne'
  exact (((continuous_const.mul hd).div hD he).smul hv).prodMk (((hd.pow 2).sub hs).div hD he)

theorem continuous_path {c : X → E n} {ρ : X → ℝ}
    (hc : Continuous c) (hr : Continuous ρ)
    (hp : ∀ x, 0 ≤ ρ x) (hn : ∀ x, ρ x = 0 → c x ≠ 0) :
    Continuous (fun z : X × unitInterval => H (c z.1) (ρ z.1) z.2) :=
  continuous_H (hc.comp continuous_fst) (hr.comp continuous_fst) continuous_snd
    (fun z => hp z.1) (fun z => hn z.1)

#print axioms D_pos
#print axioms normSq_H
#print axioms H_zero
#print axioms H_south_iff
#print axioms H_smul
#print axioms continuous_H
#print axioms continuous_path

end GrossCrossings.Directional.LensProject41
