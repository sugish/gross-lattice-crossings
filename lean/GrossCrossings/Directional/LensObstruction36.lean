import GrossCrossings.Directional.LensData31
import GrossCrossings.Directional.LensShort31
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.NormNum

/-!
# Constructing a difference map from paired open tag families

For each family weight every root by the distance to the complement of
its open set. At most one weight per family is nonzero. Pair two families
in each complex coordinate. At odd order two positive rays through roots
cannot be opposite. Normalization thus gives the required sphere map.
-/

namespace GrossCrossings.Directional.LensObstruction36

open LensSphere31

noncomputable section

/-- A single partial labeling, specified by its disjoint open fibers.
The domain is invariant under the two scalar actions. -/
structure Tags (p q : ℕ) [NeZero p] where
  U : C p → Set (S q × S q)
  opened : ∀ t, IsOpen (U t)
  unique : ∀ t u z, z ∈ U t → z ∈ U u → t = u
  transform : ∀ (a b t : C p) (z : S q × S q),
    (a • z.1, b • z.2) ∈ U ((a⁻¹ * b) * t) ↔ z ∈ U t

variable {p q K : ℕ} [NeZero p]

private def act (a b : C p) (z : S q × S q) : S q × S q := (a • z.1, b • z.2)

private theorem act_iso (a b : C p) : Isometry (act (q := q) a b) := by
  have hdist (t : C p) (x y : S q) : dist (t • x) (t • y) = dist x y :=
    (scalarIso (n := q) t).isometry.dist_eq (x : E q) (y : E q)
  refine Isometry.of_dist_eq fun x y => ?_
  simp only [act, Prod.dist_eq, hdist]

private theorem act_compl (U : Tags p q) (a b t : C p) :
    (U.U ((a⁻¹ * b) * t))ᶜ = act a b '' (U.U t)ᶜ := by
  ext z
  constructor
  · intro hz
    let w := act a⁻¹ b⁻¹ z
    have hw : act a b w = z := by simp [w, act]
    refine ⟨w, ?_, hw⟩
    intro h
    apply hz
    rw [← hw]
    exact (U.transform a b t w).mpr h
  · rintro ⟨w, hw, rfl⟩ h
    exact hw ((U.transform a b t w).mp h)

/-- We use weight one on the entire space if the complement is empty. -/
private def weight (F : Set (S q × S q)) (z : S q × S q) : ℝ := by
  classical
  exact if F.Nonempty then Metric.infDist z F else 1

private theorem weight_cont (F : Set (S q × S q)) : Continuous (weight F) := by
  classical
  unfold weight
  by_cases h : F.Nonempty
  · simp only [if_pos h]
    exact Metric.continuous_infDist_pt F
  · simp only [if_neg h]
    exact continuous_const

private theorem weight_zero {F : Set (S q × S q)} {z : S q × S q} (hz : z ∈ F) :
    weight F z = 0 := by
  classical
  rw [weight, if_pos (show F.Nonempty from ⟨z, hz⟩)]
  exact Metric.infDist_zero_of_mem hz

private theorem weight_pos {F : Set (S q × S q)} {z : S q × S q} (hF : IsClosed F)
    (hz : z ∉ F) : 0 < weight F z := by
  classical
  unfold weight
  split
  · exact (hF.notMem_iff_infDist_pos ‹F.Nonempty›).mp hz
  · exact zero_lt_one

private theorem weight_act (U : Tags p q) (a b t : C p) (z : S q × S q) :
    weight (U.U ((a⁻¹ * b) * t))ᶜ (act a b z) = weight (U.U t)ᶜ z := by
  classical
  rw [act_compl]
  simp only [weight, Set.image_nonempty, Metric.infDist_image (act_iso a b)]

local instance rootFintype : Fintype (C p) := Fintype.ofFinite _

private def arrow (U : Tags p q) (z : S q × S q) : ℂ :=
  ∑ t : C p, (weight (U.U t)ᶜ z : ℂ) * (t.val : ℂ)

private theorem arrow_cont (U : Tags p q) : Continuous (arrow U) := by
  unfold arrow
  exact continuous_finsetSum _ fun t _ =>
    (Complex.continuous_ofReal.comp (weight_cont (U.U t)ᶜ)).mul continuous_const

private theorem arrow_act (U : Tags p q) (a b : C p) (z : S q × S q) :
    arrow U (act a b z) = ((a⁻¹ * b).val : ℂ) * arrow U z := by
  unfold arrow
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft (a⁻¹ * b)) _ _ fun t => ?_
  change _ = (weight (U.U ((a⁻¹ * b) * t))ᶜ (act a b z) : ℂ) *
    (((a⁻¹ * b).val : ℂ) * (t.val : ℂ))
  rw [weight_act, mul_left_comm]

private theorem arrow_hit (U : Tags p q) {z : S q × S q} {t : C p} (hz : z ∈ U.U t) :
    arrow U z = (weight (U.U t)ᶜ z : ℂ) * (t.val : ℂ) := by
  classical
  unfold arrow
  apply Finset.sum_eq_single_of_mem t (Finset.mem_univ _)
  intro s _ hst
  have h : z ∈ (U.U s)ᶜ := fun hs => hst (U.unique s t z hs hz)
  rw [weight_zero h, Complex.ofReal_zero, zero_mul]

private theorem arrow_miss (U : Tags p q) {z : S q × S q} (hz : ∀ t, z ∉ U.U t) :
    arrow U z = 0 := by
  apply Finset.sum_eq_zero
  intro t _
  rw [weight_zero (show z ∈ (U.U t)ᶜ from hz t), Complex.ofReal_zero, zero_mul]

/-- Two rays through roots of unity of odd order cannot be opposite. -/
private theorem rays_ne_zero (ho : Odd p) (t u : C p) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (r : ℂ) * (t.val : ℂ) + (s : ℂ) * (u.val : ℂ) ≠ 0 := by
  intro hz
  have he := eq_neg_of_add_eq_zero_left hz
  have hnorm := congrArg norm he
  rw [norm_neg, norm_mul, norm_mul, norm_scalar, norm_scalar, mul_one, mul_one,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hr, abs_of_pos hs] at hnorm
  subst s
  rw [← mul_neg] at he
  have ht : (t.val : ℂ) = -(u.val : ℂ) := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') he
  have htp := (mem_rootsOfUnity' p t.val).mp t.property
  have hup := (mem_rootsOfUnity' p u.val).mp u.property
  rw [ht, ← neg_one_mul, mul_pow, ho.neg_one_pow, hup] at htp
  norm_num at htp

private theorem pair_ne (ho : Odd p) (U V : Tags p q) {z : S q × S q} {t : C p}
    (hz : z ∈ U.U t) : arrow U z + arrow V z ≠ 0 := by
  have hr := weight_pos (U.opened t).isClosed_compl (show z ∉ (U.U t)ᶜ from fun h => h hz)
  rw [arrow_hit U hz]
  by_cases hw : ∃ u, z ∈ V.U u
  · obtain ⟨u, hu⟩ := hw
    rw [arrow_hit V hu]
    exact rays_ne_zero ho t u hr (weight_pos (V.opened u).isClosed_compl (fun h => h hu))
  · rw [arrow_miss V (fun u hu => hw ⟨u, hu⟩), add_zero]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') t.val.ne_zero

private def raw (U : Fin K → Fin 2 → Tags p q) (z : S q × S q) : E K :=
  WithLp.toLp 2 (fun i => arrow (U i 0) z + arrow (U i 1) z)

private theorem raw_cont (U : Fin K → Fin 2 → Tags p q) : Continuous (raw U) := by
  exact (PiLp.continuous_toLp 2 (fun _ : Fin K => ℂ)).comp
    (continuous_pi (fun i => (arrow_cont (U i 0)).add (arrow_cont (U i 1))))

private theorem raw_ne (ho : Odd p) (U : Fin K → Fin 2 → Tags p q)
    (hcover : ∀ z, ∃ i j t, z ∈ (U i j).U t) (z : S q × S q) : raw U z ≠ 0 := by
  obtain ⟨i, j, t, ht⟩ := hcover z
  intro hz
  have he : arrow (U i 0) z + arrow (U i 1) z = 0 := congrArg (fun v : E K => v i) hz
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · exact pair_ne ho (U i 0) (U i 1) ht he
  · rw [add_comm] at he
    exact pair_ne ho (U i 1) (U i 0) ht he

private theorem raw_act (U : Fin K → Fin 2 → Tags p q) (a b : C p) (z : S q × S q) :
    raw U (act a b z) = ((a⁻¹ * b).val : ℂ) • raw U z := by
  apply PiLp.ext
  intro i
  change arrow (U i 0) (act a b z) + arrow (U i 1) (act a b z) =
    ((a⁻¹ * b).val : ℂ) * (arrow (U i 0) z + arrow (U i 1) z)
  rw [arrow_act, arrow_act, mul_add]

/-- Pairing `2*K` partial labels gives a difference map into the sphere
in `K` complex dimensions. No Euler or stable model is required. -/
theorem difference_of_tags (ho : Odd p) (U : Fin K → Fin 2 → Tags p q)
    (hcover : ∀ z, ∃ i j t, z ∈ (U i j).U t) : LensData31.Difference p q K := by
  refine ⟨fun z => LensShort31.toSphere (raw U z) (raw_ne ho U hcover z),
    LensShort31.continuous_toSphere (raw_cont U) (raw_ne ho U hcover), ?_⟩
  intro a b x y
  apply Subtype.ext
  rw [LensShort31.toSphere_val, smul_val, LensShort31.toSphere_val]
  change NormedSpace.normalize (raw U (act a b (x, y))) =
    ((a⁻¹ * b).val : ℂ) • NormedSpace.normalize (raw U (x, y))
  rw [raw_act]
  unfold NormedSpace.normalize
  rw [norm_smul, norm_scalar, one_mul, smul_comm]

end

#print axioms difference_of_tags

end GrossCrossings.Directional.LensObstruction36
