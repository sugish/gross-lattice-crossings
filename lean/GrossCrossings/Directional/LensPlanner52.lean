import GrossCrossings.Directional.LensPlannerWeight52
import GrossCrossings.Directional.LensPlannerPair52
import GrossCrossings.Directional.LensDiffPlan31
import GrossCrossings.Directional.LensSection36

/-!
# From open motion planners to axial maps of odd scalar lens spaces

The source sphere has complex dimension n and the target has complex dimension K.
Two local planners supply one complex coordinate. We normalize the resulting
difference map, conjugate the first input and descend to the lens quotients.
For n < K and odd order greater than one, the planning bound is equivalent to
the existence of a difference map, a nowhere-zero section or an axial lift.

Conventions for comparison with the paper (v48, §4). A representative
(x,y,z) in LensSection36 transforms as (a x,b y,a⁻¹ b z). With unit
representatives, the paper's tensor in the j-th slot of λ₁^∨ ⊗ λ₂ is
conj(z_j) · (x^∨ ⊗ y). For an addition-equivariant lift F the tensor in
λ₁ ⊗ λ₂ is conj(F_j(x,y)) · (x ⊗ y). Both expressions are invariant.
When n,K ≥ 2 the spheres are simply connected, so the covering-space
interpretation of the lift is addition on fundamental groups. These
identifications are on paper. Axial below uses the two actual maps and
the equation for their lift, without a fundamental-group hypothesis.
-/

noncomputable section
namespace GrossCrossings.Directional.LensPlanner52

open LensSphere31 LensTC30 LensData31
open scoped ComplexConjugate

variable {p n K : ℕ} [NeZero p]

/-- Convert nonzero tuples to unit vectors in the Euclidean norm. -/
theorem difference_of_tuple (g : S n × S n → Fin K → ℂ)
    (hc : Continuous g) (hn : ∀ z, g z ≠ 0)
    (he : ∀ (a b : C p) x y j,
      g (a • x, b • y) j = ((a⁻¹ * b).val : ℂ) * g (x, y) j) :
    Difference p n K := by
  let v (z : S n × S n) : E K := WithLp.toLp 2 (g z)
  have hv : Continuous v := (PiLp.continuous_toLp 2 (fun _ : Fin K => ℂ)).comp hc
  have hne (z : S n × S n) : v z ≠ 0 := by
    intro hz
    apply hn z
    exact funext fun j => congrArg (fun e : E K => e j) hz
  have hrot (a b : C p) (x y : S n) :
      v (a • x, b • y) = ((a⁻¹ * b).val : ℂ) • v (x, y) := by
    apply PiLp.ext
    exact he a b x y
  refine ⟨fun z => LensShort31.toSphere (v z) (hne z),
    LensShort31.continuous_toSphere hv hne, ?_⟩
  intro a b x y
  apply Subtype.ext
  change ‖v (a • x, b • y)‖⁻¹ • v (a • x, b • y) =
    ((a⁻¹ * b).val : ℂ) • (‖v (x, y)‖⁻¹ • v (x, y))
  rw [hrot, norm_smul, norm_scalar, one_mul, smul_comm]

/-- The input is a cover by actual open sets with continuous families of paths. -/
theorem difference_of_cover (ho : Odd p) (hc : Cover (L p n) (2 * K)) :
    Difference p n K := by
  obtain ⟨f, hf, hn, he, hw⟩ := LensPlannerWeight52.weighted hc
  obtain ⟨g, hg, hg₀, hg₁⟩ := LensPlannerPair52.compress ho f hf hn he hw
  exact difference_of_tuple g hg hg₀ hg₁

theorem difference_of_tc (ho : Odd p) (hk : 0 < K)
    (hc : tc (L p n) ≤ ((2 * K - 1 : ℕ) : ℕ∞)) : Difference p n K := by
  apply difference_of_cover ho
  have h := tc_le_iff.mp hc
  rwa [Nat.sub_add_cancel (show 1 ≤ 2 * K by omega)] at h

/-- The contrapositive of the planner construction in reduced TC conventions. -/
theorem lower_of_no_difference (ho : Odd p) (h : ¬ Difference p n K) :
    ((2 * K : ℕ) : ℕ∞) ≤ tc (L p n) := by
  by_cases hk : K = 0
  · simp [hk]
  have ht : ((2 * K - 1 : ℕ) : ℕ∞) < tc (L p n) :=
    lt_of_not_ge fun hc => h (difference_of_tc ho (Nat.pos_of_ne_zero hk) hc)
  have hs : ((2 * K - 1 + 1 : ℕ) : ℕ∞) ≤ tc (L p n) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact ENat.natCast_add_one_le_iff.mpr ht
  rwa [Nat.sub_add_cancel (show 1 ≤ 2 * K by omega)] at hs

/-- A geometric section obstruction gives an actual TC bound. -/
theorem lower_of_no_section (ho : Odd p) (h : ¬ LensSection36.HasSection p n K) :
    ((2 * K : ℕ) : ℕ∞) ≤ tc (L p n) :=
  lower_of_no_difference ho (fun hd => h (LensSection36.of_difference hd))

theorem tc_iff_difference (hp : 1 < p) (ho : Odd p) (hn : n < K) :
    tc (L p n) ≤ ((2 * K - 1 : ℕ) : ℕ∞) ↔ Difference p n K :=
  ⟨difference_of_tc ho ((Nat.zero_le n).trans_lt hn),
    LensDiffPlan31.from_difference_odd hp ho hn⟩

theorem tc_iff_section (hp : 1 < p) (ho : Odd p) (hn : n < K) :
    tc (L p n) ≤ ((2 * K - 1 : ℕ) : ℕ∞) ↔ LensSection36.HasSection p n K :=
  (tc_iff_difference hp ho hn).trans LensSection36.difference_iff

/-- Complex conjugation reverses the scalar action on one input. -/
def reflect (x : S n) : S n :=
  ⟨WithLp.toLp 2 (fun i => conj (x.val i)), mem_sphere_zero_iff_norm.mpr (by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    have hsq := EuclideanSpace.norm_sq_eq (x : E n)
    rw [mem_sphere_zero_iff_norm.mp x.property] at hsq
    simpa only [PiLp.toLp_apply, Complex.norm_conj] using hsq.symm)⟩

theorem continuous_reflect : Continuous (reflect (n := n)) := by
  apply Continuous.subtype_mk
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).comp (continuous_pi fun i => ?_)
  exact continuous_star.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) i).comp continuous_subtype_val)

theorem reflect_smul (a : C p) (x : S n) : reflect (a • x) = a⁻¹ • reflect x := by
  have ha : conj (a.val : ℂ) = ((a⁻¹).val : ℂ) := by
    apply mul_right_cancel₀ a.val.ne_zero
    rw [Complex.conj_mul', norm_scalar]
    simp
  apply Subtype.ext
  apply PiLp.ext
  intro i
  change conj ((a.val : ℂ) * x.val i) = ((a⁻¹).val : ℂ) * conj (x.val i)
  rw [map_mul, ha]

/-- An axial map is exhibited together with an addition-equivariant lift.
The equation on the lift specifies the character on both scalar covers. -/
def Axial (p n K : ℕ) [NeZero p] : Prop :=
  ∃ (f : S n × S n → S K) (g : L p n × L p n → L p K),
    Continuous f ∧ Continuous g ∧
    (∀ (a b : C p) x y, f (a • x, b • y) = (a * b) • f (x, y)) ∧
    ∀ z, g (LensSection36.base p z) = LensPlan31.q (f z)

/-- Descend the lifted map along the two scalar quotients. -/
theorem axial_of_difference (hd : Difference p n K) : Axial p n K := by
  obtain ⟨B, hB, he⟩ := hd
  let f : S n × S n → S K := B ∘ Prod.map reflect id
  have hf : Continuous f := hB.comp (continuous_reflect.prodMap continuous_id)
  have ha (a b : C p) (x y : S n) : f (a • x, b • y) = (a * b) • f (x, y) := by
    change B (reflect (a • x), b • y) = (a * b) • B (reflect x, y)
    rw [reflect_smul, he, inv_inv]
  have hq := LensSection36.base_open p n
  choose r hr using hq.surjective
  let g : L p n × L p n → L p K := fun t => LensPlan31.q (f (r t))
  have hg (z : S n × S n) : g (LensSection36.base p z) = LensPlan31.q (f z) := by
    have h := hr (LensSection36.base p z)
    obtain ⟨a, hx⟩ := Quotient.exact (congrArg Prod.fst h)
    obtain ⟨b, hy⟩ := Quotient.exact (congrArg Prod.snd h)
    have heq : (a • z.1, b • z.2) = r (LensSection36.base p z) := Prod.ext hx hy
    unfold g
    rw [← heq, ha, LensPlan31.rotate]
  refine ⟨f, g, hf, hq.isQuotientMap.continuous_iff.mpr ?_, ha, hg⟩
  rw [show g ∘ LensSection36.base p = LensPlan31.q ∘ f from funext hg]
  exact (covering p K).isOpenQuotientMap.continuous.comp hf

theorem difference_of_axial (h : Axial p n K) : Difference p n K := by
  obtain ⟨f, _, hf, _, he, _⟩ := h
  refine ⟨f ∘ Prod.map reflect id, hf.comp (continuous_reflect.prodMap continuous_id), ?_⟩
  intro a b x y
  change f (reflect (a • x), b • y) = (a⁻¹ * b) • f (reflect x, y)
  rw [reflect_smul, he]

theorem tc_iff_axial (hp : 1 < p) (ho : Odd p) (hn : n < K) :
    tc (L p n) ≤ ((2 * K - 1 : ℕ) : ℕ∞) ↔ Axial p n K :=
  (tc_iff_difference hp ho hn).trans ⟨axial_of_difference, difference_of_axial⟩

theorem lower_of_no_axial (ho : Odd p) (h : ¬ Axial p n K) :
    ((2 * K : ℕ) : ℕ∞) ≤ tc (L p n) :=
  lower_of_no_difference ho (fun hd => h (axial_of_difference hd))

/-- A least axial index K ≥ n locates reduced TC within one unit. -/
theorem window (hp : 1 < p) (ho : Odd p) (hn : n ≤ K)
    (h₀ : ¬ Axial p n K) (h₁ : Axial p n (K + 1)) :
    ((2 * K : ℕ) : ℕ∞) ≤ tc (L p n) ∧ tc (L p n) ≤ ((2 * K + 1 : ℕ) : ℕ∞) := by
  refine ⟨lower_of_no_axial ho h₀, ?_⟩
  have ht := (tc_iff_axial hp ho (Nat.lt_succ_of_le hn)).mpr h₁
  rwa [show 2 * (K + 1) - 1 = 2 * K + 1 by omega] at ht

/-- The geometric input still needed for the v48 numerical lower bound is explicit. -/
theorem example_of_no_axial (h : ¬ Axial 5 125 221) :
    (442 : ℕ∞) ≤ LensProfile31.T 5 124 := by
  exact lower_of_no_axial (by decide : Odd 5) h

#print axioms difference_of_cover
#print axioms lower_of_no_section
#print axioms tc_iff_section
#print axioms tc_iff_axial
#print axioms lower_of_no_axial
#print axioms window
#print axioms example_of_no_axial
end GrossCrossings.Directional.LensPlanner52
