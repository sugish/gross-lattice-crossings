import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues

/-!
# From cylindrical coordinates to the marked length density

Start with the first radius `r`, the longitudinal coordinate `q` of the
second vector and its perpendicular radius `ρ`. This file carries out the
changes `s = √(ρ²+q²)`, `q = r*t`, `u = 2*|t|` for nonnegative Borel tests.
The primitive-frame mean, fourfold multiplicity and the initial spherical
and cylindrical coordinates are inputs, not conclusions of this calculation.
-/

namespace GrossCrossings.Directional.ThreeShear

open Real Set MeasureTheory
open scoped ENNReal

noncomputable section

def fold (t : ℝ) : ℝ := 2*|t|

def band : Set ℝ := Icc (-(1/2)) (1/2)

theorem measurable_fold : Measurable fold := by
  unfold fold
  fun_prop

/-- The full pushforward, with both endpoints retained. -/
theorem fold_map :
    Measure.map fold (volume.restrict band) = volume.restrict (Icc (0:ℝ) 1) := by
  unfold band
  apply Measure.ext_of_Iic
  intro x
  have hpre : fold ⁻¹' Iic x ∩ Icc (-(1/2)) (1/2) =
      Icc (-(min x 1)/2) (min x 1/2) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, fold]
    rw [show (2*|t| ≤ x) ↔ |t| ≤ x/2 by constructor <;> intro h <;> linarith, abs_le]
    rcases le_total x 1 with hx | hx
    · rw [min_eq_left hx]
      constructor
      · rintro ⟨⟨hl, hu⟩, _⟩
        exact ⟨by linarith, hu⟩
      · rintro ⟨hl, hu⟩
        exact ⟨⟨by linarith, hu⟩, ⟨by linarith, by linarith⟩⟩
    · rw [min_eq_right hx]
      constructor
      · rintro ⟨_, hl, hu⟩
        exact ⟨by linarith, hu⟩
      · rintro ⟨hl, hu⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hu⟩⟩
  have hpost : Iic x ∩ Icc (0:ℝ) 1 = Icc 0 (min x 1) := by
    ext t
    simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
    tauto
  rw [Measure.map_apply measurable_fold measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage measurable_fold),
    Measure.restrict_apply measurableSet_Iic, hpre, hpost, Real.volume_Icc, Real.volume_Icc]
  congr 1
  ring

theorem fold_lintegral {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t in band, f (fold t)) = ∫⁻ u in Icc (0:ℝ) 1, f u := by
  rw [← lintegral_map hf measurable_fold, fold_map]

theorem fold_integral {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ t in band, f (fold t)) = ∫ u in Icc (0:ℝ) 1, f u := by
  rw [← integral_map measurable_fold.aemeasurable hf.aestronglyMeasurable, fold_map]

variable {r q : ℝ}

/-- Longitudinal coordinate in the direction of the first vector. -/
theorem longitudinal (hr : 0 < r) (g : ℝ → ℝ≥0∞) :
    (∫⁻ q in Icc (-(r/2)) (r/2), g q) =
      ENNReal.ofReal r * ∫⁻ t in band, g (r*t) := by
  have him : (fun t => r*t) '' band = Icc (-(r/2)) (r/2) := by
    ext q
    constructor
    · rintro ⟨t, ⟨hl, hu⟩, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hl, hu⟩
      exact ⟨q/r, ⟨(le_div_iff₀ hr).mpr (by linarith),
        (div_le_iff₀ hr).mpr (by linarith)⟩, mul_div_cancel₀ q hr.ne'⟩
  have hd : ∀ t ∈ band, HasDerivWithinAt (fun x => r*x) r band t := by
    intro t _
    simpa using ((hasDerivAt_id' t).const_mul r).hasDerivWithinAt (s := band)
  have hm : MonotoneOn (fun t => r*t) band :=
    fun _ _ _ _ h => mul_le_mul_of_nonneg_left h hr.le
  rw [← him, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    (show MeasurableSet band from measurableSet_Icc) hd hm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

def radius (q ρ : ℝ) := √(ρ^2 + q^2)

def cutoff (r q : ℝ) := √(r^2 - q^2)

private theorem bound_sq (hr : 0 < r) (hq : q ∈ Icc (-(r/2)) (r/2)) :
    0 < r^2 - q^2 := by
  have h := sq_le_sq' hq.1 hq.2
  nlinarith

/-- The perpendicular polar variable gives all second lengths above `r`. -/
theorem radial_image (hr : 0 < r) (hq : q ∈ Icc (-(r/2)) (r/2)) :
    radius q '' Ici (cutoff r q) = Ici r := by
  have hp := (bound_sq hr hq).le
  ext s
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    have hl := pow_le_pow_left₀ (Real.sqrt_nonneg _) (show √(r^2-q^2) ≤ ρ from hρ) 2
    rw [Real.sq_sqrt hp] at hl
    exact (Real.le_sqrt hr.le (by positivity : 0 ≤ ρ^2 + q^2)).mpr (by linarith)
  · intro hs
    have hrs : r ≤ s := hs
    have h := pow_le_pow_left₀ hr.le hrs 2
    refine ⟨cutoff s q, Real.sqrt_le_sqrt (by linarith : r^2 - q^2 ≤ s^2 - q^2), ?_⟩
    rw [radius, cutoff, Real.sq_sqrt (by linarith : 0 ≤ s^2 - q^2), sub_add_cancel,
      Real.sqrt_sq (hr.le.trans hrs)]

/-- The Jacobian of the second length cancels the perpendicular radius.
This holds for arbitrary nonnegative tests, including indicators. -/
theorem radial (hr : 0 < r) (hq : q ∈ Icc (-(r/2)) (r/2)) (g : ℝ → ℝ≥0∞) :
    (∫⁻ ρ in Ici (cutoff r q), ENNReal.ofReal ρ * g (radius q ρ)) =
      ∫⁻ s in Ici r, ENNReal.ofReal s * g s := by
  have hpos (ρ : ℝ) (hρ : ρ ∈ Ici (cutoff r q)) : 0 < ρ :=
    (Real.sqrt_pos.mpr (bound_sq hr hq)).trans_le hρ
  have hd : ∀ ρ ∈ Ici (cutoff r q), HasDerivWithinAt (radius q)
      (ρ / radius q ρ) (Ici (cutoff r q)) ρ := by
    intro ρ hρ
    have hp := hpos ρ hρ
    have hd' : HasDerivAt (fun x : ℝ => x^2 + q^2) (2*ρ) ρ := by
      simpa using ((hasDerivAt_id' ρ).pow 2).add_const (q^2)
    have hsq : ρ^2 + q^2 ≠ 0 := by positivity
    have hroot := hd'.sqrt hsq
    rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at hroot
    exact hroot.hasDerivWithinAt
  have hm : MonotoneOn (radius q) (Ici (cutoff r q)) := by
    intro a ha b _ hab
    exact Real.sqrt_le_sqrt (show a^2 + q^2 ≤ b^2 + q^2 from by
      linarith [pow_le_pow_left₀ (hpos a ha).le hab 2])
  rw [← radial_image hr hq,
    lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ici hd hm]
  refine setLIntegral_congr_fun measurableSet_Ici ?_
  intro ρ hρ
  have hp := hpos ρ hρ
  have hrad : 0 < radius q ρ := by unfold radius; positivity
  dsimp only
  rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hp.le hrad.le), div_mul_cancel₀ _ hrad.ne']

/-- The second-vector integral after the angular variable in its
perpendicular plane has been integrated out. -/
def cylindrical (r : ℝ) (f : ℝ → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ q in Icc (-(r/2)) (r/2), ∫⁻ ρ in Ici (cutoff r q),
    ENNReal.ofReal ρ * f (radius q ρ) (fold (q/r))

theorem cylindrical_eq (hr : 0 < r) {f : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    cylindrical r f =
      ENNReal.ofReal r * ∫⁻ s in Ici r, ENNReal.ofReal s * ∫⁻ u in Icc (0:ℝ) 1, f s u := by
  have hrad (q : ℝ) (hq : q ∈ Icc (-(r/2)) (r/2)) :=
    radial hr hq (fun s => f s (fold (q/r)))
  have he : cylindrical r f =
      ∫⁻ q in Icc (-(r/2)) (r/2), ∫⁻ s in Ici r, ENNReal.ofReal s * f s (fold (q/r)) :=
    setLIntegral_congr_fun measurableSet_Icc hrad
  have hm : Measurable (Function.uncurry
      (fun t s => ENNReal.ofReal s * f s (fold t))) :=
    measurable_snd.ennreal_ofReal.mul
      (hf.comp (measurable_snd.prodMk (measurable_fold.comp measurable_fst)))
  have hq (t : ℝ) : r*t/r = t := by field_simp
  rw [he, longitudinal hr]
  simp_rw [hq]
  rw [lintegral_lintegral_swap (f := fun t s => ENNReal.ofReal s * f s (fold t))
    hm.aemeasurable]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ici ?_
  intro s _
  have hfs : Measurable (f s) := hf.comp (measurable_const.prodMk measurable_id)
  dsimp only
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, fold_lintegral hfs]

/-- Real series convention: the index zero contributes zero. -/
def zetaTwo : ℝ := ∑' n : ℕ, (1:ℝ)/(n:ℝ)^2

theorem zetaTwo_eq : zetaTwo = π^2/6 := hasSum_zeta_two.tsum_eq

/-- One sign for each vector. The reduced lengths are already ordered. -/
def weight (Z : ℝ) : ℝ := 1 / ((Fintype.card (Bool × Bool) : ℝ) * Z * zetaTwo)

/-- Surface area of the first sphere and full angle of the second circle. -/
def angles (r : ℝ) : ℝ := (4*π*r^2) * (2*π)

theorem normalization {Z : ℝ} (hZ : 0 < Z) (r : ℝ) :
    weight Z * angles r * r = 12/Z * r^3 := by
  rw [weight, angles, zetaTwo_eq]
  norm_num
  have hp := Real.pi_pos
  field_simp
  ring

/-- Equation (5) from the cylindrical primitive-frame integral. Here `Z`
stands for ζ(3). The tests need only be Borel in the second length and
mark for each fixed first length. Unbounded nonnegative tests are allowed. -/
theorem frame_to_lengths {Z : ℝ} (hZ : 0 < Z) {F : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hF : ∀ r, Measurable (Function.uncurry (F r))) :
    ENNReal.ofReal (weight Z) *
        (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (angles r) * cylindrical r (F r)) =
      ENNReal.ofReal (12/Z) *
        ∫⁻ r in Ioi (0:ℝ), ∫⁻ s in Ici r, ∫⁻ u in Icc (0:ℝ) 1,
          ENNReal.ofReal (r^3*s) * F r s u := by
  rw [← lintegral_const_mul' (ENNReal.ofReal (weight Z)) _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (ENNReal.ofReal (12/Z)) _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi ?_
  intro r hr
  have hr' : 0 < r := hr
  have ha : 0 ≤ angles r := by unfold angles; positivity
  dsimp only
  rw [cylindrical_eq hr' (hF r), ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul' ha, ← ENNReal.ofReal_mul' hr'.le, normalization hZ,
    ENNReal.ofReal_mul (show 0 ≤ 12 / Z by positivity), mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ici ?_
  intro s _
  dsimp only
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul (show 0 ≤ r^3 by positivity), mul_assoc]

/-- Radial integration in a Euclidean space for nonnegative Borel tests. -/
theorem polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f ‖x‖ ∂μ) = μ.toSphere univ *
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^(Module.finrank ℝ E - 1)) * f r := by
  let n := Module.finrank ℝ E - 1
  let g := fun p : Metric.sphere (0:E) 1 × Ioi (0:ℝ) => f p.2
  have hg : Measurable g := hf.comp (measurable_subtype_coe.comp measurable_snd)
  calc
    _ = ∫⁻ x : ({(0)}ᶜ : Set E), f ‖x.1‖ ∂(μ.comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun x => f ‖x‖),
        restrict_compl_singleton]
    _ = ∫⁻ p, g p ∂μ.toSphere.prod (Measure.volumeIoiPow n) := by
      simpa only [g, homeomorphUnitSphereProd_apply_snd_coe] using
        μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp hg
    _ = μ.toSphere univ * ∫⁻ x : Ioi (0:ℝ), f x ∂Measure.volumeIoiPow n := by
      rw [lintegral_prod g hg.aemeasurable]
      dsimp only [g]
      rw [lintegral_const, mul_comm]
    _ = _ := by
      have hd : Measurable (fun x : Ioi (0:ℝ) => ENNReal.ofReal (x.val^n)) := by fun_prop
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hd
        (g := fun x : Ioi (0:ℝ) => f x.val) (hf.comp measurable_subtype_coe)]
      exact congrArg (μ.toSphere univ * ·) (lintegral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => ENNReal.ofReal (r^n) * f r))

theorem sphere_three :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ =
      ENNReal.ofReal (4*π) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
    EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat]
  rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
  congr 1
  ring

theorem circle_two :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere univ =
      ENNReal.ofReal (2*π) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
    EuclideanSpace.volume_ball_fin_two]
  norm_num

theorem first_radius {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : EuclideanSpace ℝ (Fin 3), f ‖x‖) =
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (4*π*r^2) * f r := by
  rw [polar volume hf, sphere_three, finrank_euclideanSpace_fin,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi ?_
  intro r _
  dsimp only
  rw [ENNReal.ofReal_mul (show 0 ≤ 4*π by positivity), mul_assoc]

theorem perpendicular_radius {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : EuclideanSpace ℝ (Fin 2), f ‖x‖) =
      ∫⁻ ρ in Ioi (0:ℝ), ENNReal.ofReal (2*π*ρ) * f ρ := by
  rw [polar volume hf, circle_two, finrank_euclideanSpace_fin,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi ?_
  intro ρ _
  dsimp only
  rw [ENNReal.ofReal_mul (show 0 ≤ 2*π by positivity), mul_assoc,
    show (2:ℕ)-1 = 1 by rfl, pow_one]

end

end GrossCrossings.Directional.ThreeShear
