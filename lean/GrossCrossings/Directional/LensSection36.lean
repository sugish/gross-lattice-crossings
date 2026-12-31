import GrossCrossings.Directional.LensData31
import GrossCrossings.Directional.LensShort31

/-!
# Nowhere zero sections and difference maps

The total space is the orbit quotient of two sphere factors and a complex
vector space. A section determines a unique vector over each pair of lifted
base points. Local injectivity on the base and openness of the total quotient
give continuity of this vector. Normalization then yields the sphere map.
-/

noncomputable section
namespace GrossCrossings.Directional.LensSection36

open LensSphere31 LensData31 Topology

variable {p q K : ℕ} [NeZero p]

/-- The two scalar rotations on the base and their relative scalar on the fiber. -/
local instance diagonal : MulAction (C p × C p) ((S q × S q) × E K) where
  smul g z := ((g.1 • z.1.1, g.2 • z.1.2), ((g.1⁻¹ * g.2).val : ℂ) • z.2)
  one_smul z := by
    change (((1 : C p) • z.1.1, (1 : C p) • z.1.2), ((((1 : C p)⁻¹ * 1).val) : ℂ) • z.2) = z
    simp
  mul_smul g h z := by
    rcases g with ⟨a, b⟩
    rcases h with ⟨c, d⟩
    have hm : (a * c)⁻¹ * (b * d) = (a⁻¹ * b) * (c⁻¹ * d) := by
      rw [mul_inv_rev]
      ac_rfl
    change (((a * c) • z.1.1, (b * d) • z.1.2), (((a * c)⁻¹ * (b * d)).val : ℂ) • z.2) =
      ((a • c • z.1.1, b • d • z.1.2), ((a⁻¹ * b).val : ℂ) • ((c⁻¹ * d).val : ℂ) • z.2)
    rw [mul_smul, mul_smul, hm, ← mul_smul ((a⁻¹ * b).val : ℂ)]
    rfl

local instance : ContinuousConstSMul (C p × C p) ((S q × S q) × E K) where
  continuous_const_smul g :=
    ((continuous_fst.fst.const_smul g.1).prodMk
      (continuous_fst.snd.const_smul g.2)).prodMk
        (continuous_snd.const_smul ((g.1⁻¹ * g.2).val : ℂ))

/-- Total space of the associated vector bundle, with its quotient topology. -/
abbrev Total (p q K : ℕ) [NeZero p] :=
  Quotient (MulAction.orbitRel (C p × C p) ((S q × S q) × E K))

/-- Projection of the two sphere coordinates to the product of lens spaces. -/
def base (p : ℕ) [NeZero p] : S q × S q → L p q × L p q :=
  Prod.map (Quotient.mk _) (Quotient.mk _)

/-- The class represented by a pair of sphere points and a fiber vector. -/
def point (p : ℕ) [NeZero p] (z : S q × S q) (v : E K) : Total p q K :=
  Quotient.mk _ (z, v)

theorem base_smul (a b : C p) (x y : S q) :
    base p (a • x, b • y) = base p (x, y) :=
  Prod.ext (Quotient.sound ⟨a, rfl⟩) (Quotient.sound ⟨b, rfl⟩)

theorem point_smul (a b : C p) (x y : S q) (v : E K) :
    point p (a • x, b • y) (((a⁻¹ * b).val : ℂ) • v) = point p (x, y) v :=
  Quotient.sound ⟨(a, b), rfl⟩

theorem base_open (p q : ℕ) [NeZero p] : IsOpenQuotientMap (base p (q := q)) :=
  (covering p q).isOpenQuotientMap.prodMap (covering p q).isOpenQuotientMap

theorem point_open (p q K : ℕ) [NeZero p] :
    IsOpenQuotientMap (fun z : (S q × S q) × E K => point p z.1 z.2) :=
  MulAction.isOpenQuotientMap_quotientMk

private theorem orbit_of_eq {z z' : S q × S q} (h : base p z = base p z') :
    ∃ a b : C p, (a • z'.1, b • z'.2) = z := by
  obtain ⟨a, ha⟩ := Quotient.exact (congrArg Prod.fst h)
  obtain ⟨b, hb⟩ := Quotient.exact (congrArg Prod.snd h)
  exact ⟨a, b, Prod.ext ha hb⟩

/-- Projection out of the total space. -/
def proj : Total p q K → L p q × L p q :=
  Quotient.lift (fun z => base p z.1) (by
    intro u v huv
    obtain ⟨⟨a, b⟩, h⟩ := huv
    rw [← h]
    exact base_smul a b v.1.1 v.1.2)

@[simp] theorem proj_point (z : S q × S q) (v : E K) : proj (point p z v) = base p z := rfl

theorem continuous_proj : Continuous (proj (p := p) (q := q) (K := K)) :=
  (point_open p q K).isQuotientMap.continuous_iff.mpr
    ((base_open p q).continuous.comp continuous_fst)

theorem point_injective (z : S q × S q) :
    Function.Injective (point p z (K := K)) := by
  intro u v huv
  obtain ⟨⟨a, b⟩, h⟩ := Quotient.exact huv
  have ha : a • z.1 = z.1 := congrArg (fun t => t.1.1) h
  have hb : b • z.2 = z.2 := congrArg (fun t => t.1.2) h
  have hv : ((a⁻¹ * b).val : ℂ) • v = u := congrArg Prod.snd h
  have hc := isCancelSMul_iff_eq_one_of_smul_eq.mp (inferInstance : IsCancelSMul (C p) (S q))
  have ha' : a = 1 := hc a z.1 ha
  have hb' : b = 1 := hc b z.2 hb
  simpa [ha', hb'] using hv.symm

theorem exists_point (z : S q × S q) (e : Total p q K) (he : proj e = base p z) :
    ∃ v : E K, point p z v = e := by
  obtain ⟨⟨z', v⟩, rfl⟩ := (point_open p q K).surjective e
  obtain ⟨a, b, h⟩ := orbit_of_eq (show base p z = base p z' from he.symm)
  refine ⟨((a⁻¹ * b).val : ℂ) • v, ?_⟩
  rw [← h]
  exact point_smul a b z'.1 z'.2 v

private theorem base_local (p q : ℕ) [NeZero p] : IsLocallyInjective (base p (q := q)) := by
  intro z
  have h := (covering p q).isCoveringMap.isLocalHomeomorph.isLocallyInjective
  obtain ⟨U, hu, h₁, hU⟩ := h z.1
  obtain ⟨V, hv, h₂, hV⟩ := h z.2
  refine ⟨U ×ˢ V, hu.prod hv, ⟨h₁, h₂⟩, ?_⟩
  intro x hx y hy he
  exact Prod.ext (hU hx.1 hy.1 (congrArg Prod.fst he)) (hV hx.2 hy.2 (congrArg Prod.snd he))

/-- Over a product of evenly covered neighborhoods, a vector coordinate
can be recovered continuously from the class and the chosen base lift. -/
theorem continuous_of_point {f : S q × S q → E K}
    (h : Continuous (fun z => point p z (f z))) : Continuous f := by
  rw [continuous_def]
  intro V hV
  apply isOpen_iff_forall_mem_open.mpr
  intro z hz
  obtain ⟨U, hU, hzU, hj⟩ := base_local p q z
  refine ⟨_, ?_, hU.inter (((point_open p q K).isOpenMap _ (hU.prod hV)).preimage h), ?_⟩
  · rintro y ⟨hy, ⟨⟨z', v⟩, ⟨hz', hv⟩, he⟩⟩
    have heq : z' = y := hj hz' hy (congrArg proj he)
    subst z'
    have hv' : v = f y := point_injective (p := p) y he
    exact show f y ∈ V from hv' ▸ hv
  · exact ⟨hzU, (z, f z), ⟨hzU, hz⟩, rfl⟩

private def rep (t : L p q × L p q) : S q × S q :=
  Classical.choose ((base_open p q).surjective t)

private def descend (p : ℕ) [NeZero p] (f : S q × S q → E K) (t : L p q × L p q) :
    Total p q K := point p (rep t) (f (rep t))

private theorem descend_base {f : S q × S q → E K}
    (he : ∀ (a b : C p) x y, f (a • x, b • y) = ((a⁻¹ * b).val : ℂ) • f (x, y))
    (z : S q × S q) : descend p f (base p z) = point p z (f z) := by
  have hr : base p (rep (base p z)) = base p z :=
    Classical.choose_spec ((base_open p q).surjective _)
  obtain ⟨a, b, h⟩ := orbit_of_eq hr
  unfold descend
  rw [← h, he]
  exact point_smul a b z.1 z.2 (f z)

private theorem continuous_descend {f : S q × S q → E K} (hf : Continuous f)
    (he : ∀ (a b : C p) x y, f (a • x, b • y) = ((a⁻¹ * b).val : ℂ) • f (x, y)) :
    Continuous (descend p f) := by
  apply (base_open p q).isQuotientMap.continuous_iff.mpr
  rw [show descend p f ∘ base p = fun z => point p z (f z) from funext (descend_base he)]
  exact (point_open p q K).continuous.comp (continuous_id.prodMk hf)

/-- The zero section of the associated bundle. -/
def zero : L p q × L p q → Total p q K := descend p (fun _ => 0)

@[simp] theorem zero_base (z : S q × S q) :
    zero (K := K) (base p z) = point p z 0 :=
  descend_base (f := fun _ => 0) (by intros; simp) z

theorem continuous_zero : Continuous (zero (p := p) (q := q) (K := K)) :=
  continuous_descend (f := fun _ => 0) continuous_const (by intros; simp)

@[simp] theorem proj_zero (t : L p q × L p q) : proj (zero (K := K) t) = t := by
  obtain ⟨z, rfl⟩ := (base_open p q).surjective t
  rw [zero_base, proj_point]

/-- Existence of an actual continuous right inverse disjoint from the zero section. -/
def HasSection (p q K : ℕ) [NeZero p] : Prop :=
  ∃ s : L p q × L p q → Total p q K, Continuous s ∧
    (∀ t, proj (s t) = t) ∧ ∀ t, s t ≠ zero t

/-- Lifting a section over the two sphere covers gives a continuous vector
which transforms by the relative scalar. The lift also works at zeros. -/
theorem lift_section (s : L p q × L p q → Total p q K) (hs : Continuous s)
    (hr : ∀ t, proj (s t) = t) :
    ∃ f : S q × S q → E K, Continuous f ∧ (∀ z, point p z (f z) = s (base p z)) ∧
      ∀ (a b : C p) x y, f (a • x, b • y) = ((a⁻¹ * b).val : ℂ) • f (x, y) := by
  choose f hf using fun z => exists_point z (s (base p z)) (hr _)
  refine ⟨f, continuous_of_point (p := p) ?_, hf, ?_⟩
  · rw [show (fun z => point p z (f z)) = s ∘ base p from funext hf]
    exact hs.comp (base_open p q).continuous
  · intro a b x y
    apply point_injective (p := p) (a • x, b • y)
    rw [hf, base_smul, point_smul, hf]

/-- A nowhere zero section lifts and normalizes to a sphere-valued difference map. -/
theorem from_section (h : HasSection p q K) : Difference p q K := by
  obtain ⟨s, hs, hr, hn⟩ := h
  obtain ⟨f, hc, hf, he⟩ := lift_section s hs hr
  have hne : ∀ z, f z ≠ 0 := by
    intro z hz
    apply hn (base p z)
    rw [← hf, hz, zero_base]
  refine ⟨fun z => LensShort31.toSphere (f z) (hne z),
    LensShort31.continuous_toSphere hc hne, ?_⟩
  intro a b x y
  apply Subtype.ext
  change ‖f (a • x, b • y)‖⁻¹ • f (a • x, b • y) =
    ((a⁻¹ * b).val : ℂ) • (‖f (x, y)‖⁻¹ • f (x, y))
  rw [he, norm_smul, norm_scalar, one_mul, smul_comm]

/-- A difference map descends to a continuous nowhere zero section. -/
theorem of_difference (h : Difference p q K) : HasSection p q K := by
  obtain ⟨B, hB, he⟩ := h
  let f (z : S q × S q) : E K := B z
  have hf : Continuous f := continuous_subtype_val.comp hB
  have ha : ∀ (a b : C p) x y, f (a • x, b • y) = ((a⁻¹ * b).val : ℂ) • f (x, y) := by
    intro a b x y
    unfold f
    rw [he, smul_val]
  refine ⟨descend p f, continuous_descend hf ha, ?_, ?_⟩
  · intro t
    obtain ⟨z, rfl⟩ := (base_open p q).surjective t
    rw [descend_base ha, proj_point]
  · intro t
    obtain ⟨z, rfl⟩ := (base_open p q).surjective t
    rw [descend_base ha, zero_base]
    exact fun hz => ne_zero_of_mem_unit_sphere (B z) (point_injective (p := p) z hz)

theorem difference_iff : Difference p q K ↔ HasSection p q K :=
  ⟨of_difference, from_section⟩

#print axioms lift_section
#print axioms from_section
#print axioms difference_iff

end GrossCrossings.Directional.LensSection36
