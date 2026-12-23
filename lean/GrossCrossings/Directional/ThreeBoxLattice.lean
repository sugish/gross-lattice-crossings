import GrossCrossings.Directional.ThreeBoxPlane
import GrossCrossings.Directional.ThreeBoxSigns
import GrossCrossings.Directional.ThreeBoxGuard
import GrossCrossings.Directional.ThreeBoxTransfer
import GrossCrossings.Directional.ThreeSaturation
import GrossCrossings.Directional.ThreeReduced
import GrossCrossings.Directional.ThreePlaneUnique

/-!
# Transport of a selected minimizing pair

A small distortion sends a pair in the eroded box to a strictly
reduced pair. The covolume bound puts every competing vector in its
plane. Saturation and uniqueness then identify the observed marks
even if the choice of minimizing pair is arbitrary.
-/

namespace GrossCrossings.Directional.ThreeBoxLattice

open ThreeMarkPerturb ThreeBoxComplement ThreeBoxTransfer
open scoped RealInnerProductSpace
noncomputable section

abbrev Space := ThreeReduced.Space
variable {L M : Submodule ℤ Space} {u v x y : Space} {b δ : ℝ}

/-- On the part of the lattice relevant to the two minima, it suffices
to reduce in the integer plane. -/
theorem lift_frame (hu : u ∈ M) (hv : v ∈ M) (hp : 0 < ‖u‖)
    (hlt : ‖u‖ < ‖v‖) (hred : 2 * |⟪u,v⟫| < ‖u‖^2)
    (hplane : ∀ w ∈ M, ‖w‖ ≤ ‖v‖ → w ∈ ThreeReduced.integerPlane u v) :
    ThreeSaturation.Frame M u v := by
  have h := ThreeReduced.successive_minima hp hlt.le hred.le
  refine ⟨hu, hv, ThreeReduced.independent hp hlt.le hred.le, ?_, ?_⟩
  · intro w hw hw0
    by_contra! hs
    exact hs.not_ge (h.1.2 ⟨w, hplane w hw (hs.trans hlt).le, hw0, le_rfl⟩)
  · intro w hw hi
    by_contra! hs
    exact (max_lt hlt hs).not_ge (h.2.2 ⟨u, ThreeReduced.left_mem u v,
      w, hplane w hw hs.le, hi, le_max_left _ _, le_max_right _ _⟩)

def coordinates (b : ℝ) (u v : Space) : Point :=
  (ThreeBoxGuard.R ‖u‖ ‖v‖, ThreeBoxGuard.Q ‖v‖ b, mark u v)

def guardBox (B : Box) : ThreeBoxGuard.Box :=
  ⟨B.x.lo, B.x.hi, B.y.lo, B.y.hi, B.z.lo, B.z.hi, B.x.h1, B.y.h1, B.z.h1⟩

/-- The two ordered lines are unique, allowing the two signs independently. -/
def uniqueLines (L : Submodule ℤ Space) (u v : Space) : Prop :=
  ∀ x y, ThreeSaturation.Frame L x y → (x = u ∨ x = -u) ∧ (y = v ∨ y = -v)

open Classical in
/-- The paper assigns zero to the mark on the ambiguous locus. -/
def observed (b : ℝ) (L : Submodule ℤ Space) (u v : Space) : Point :=
  (ThreeBoxGuard.R ‖u‖ ‖v‖, ThreeBoxGuard.Q ‖v‖ b,
    if uniqueLines L u v then mark u v else 0)

private theorem same_sign {a b c : Space} (ha : a = c ∨ a = -c) (hb : b = c ∨ b = -c) :
    a = b ∨ a = -b := by
  rcases ha with rfl | ha <;> rcases hb with hb | hb <;> simp_all

variable [DiscreteTopology M] [IsZLattice ℝ M]

/-- The shortest pair in the target is allowed to be selected independently. -/
theorem reselect (A : Space ≃ₗ[ℝ] Space) (h : ThreeSaturation.Frame L u v)
    (h' : ThreeSaturation.Frame M x y) (hA : ∀ w, A w ∈ M ↔ w ∈ L)
    (hc : ZLattice.covolume M = 1) (hb : b ≤ 1) (ht : ‖v‖ ≤ b)
    (hd : 0 < δ) (hs : δ ≤ 1 / 10) (hm : ∀ w, ThreeBoxGuard.Distort δ ‖w‖ ‖A w‖)
    {B : Box} (hi : coordinates b u v ∈ core B δ) :
    ‖y‖ < b ∧ uniqueLines M x y ∧ observed b M x y ∈ B.interior := by
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (h.indep.ne_zero 0)
  obtain ⟨hi', hlt, ht', hang⟩ := ThreeBoxGuard.transport
    (B := guardBox B) A.toLinearMap hd hs hm hu h.ordered ht hi
  have hp := (hm u).pos hu
  have hred : 2 * |⟪A u,A v⟫| < ‖A u‖^2 := by
    change mark (A u) (A v) < 1 at hang
    rw [mark, div_lt_iff₀ (pow_pos hp 2), one_mul] at hang
    exact hang
  have hplane := ThreeBoxPlane.short_plane h hA hc hlt (ht'.trans_le hb)
  have hf := lift_frame ((hA u).mpr h.left) ((hA v).mpr h.right) hp hlt hred hplane
  obtain ⟨h₁, h₂, h₃⟩ := ThreeBoxSigns.marks hf h' hplane hlt hred
  have uniq : uniqueLines M x y := by
    intro w z hwz
    have hw := ThreeBoxSigns.signs hf hwz hplane hlt hred
    have hx := ThreeBoxSigns.signs hf h' hplane hlt hred
    exact ⟨same_sign hw.1 hx.1, same_sign hw.2 hx.2⟩
  refine ⟨h₂.trans_lt ht', uniq, ?_⟩
  unfold observed
  rw [if_pos uniq, h₁, h₂, h₃]
  exact hi'

open Set MeasureTheory ThreeShrinking ThreeComparison

variable {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
  [TopologicalSpace X] [T2Space X] {μ ν : Measure X} {π : Measure G}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
  {act : X → G → X} {D : X → ℝ} {H τ E d η K m : ℝ}

/-- A conditional finite form of the marked estimate for a family of actual
unimodular lattices. The reference law, ball estimate and smooth-test inputs
remain hypotheses. The box transport and the treatment of ties are conclusions. -/
theorem lattice_discrepancy (Λ : X → Submodule ℤ Space)
    [∀ j, DiscreteTopology (Λ j)] [∀ j, IsZLattice ℝ (Λ j)]
    (v z : X → Space) (hf : ∀ j, ThreeSaturation.Frame (Λ j) (v j) (z j))
    (hc : ∀ j, ZLattice.covolume (Λ j) = 1) (hb : b ≤ 1)
    (hd : 0 ≤ d) (hη : 0 < η) (hm : 0 < m) (hK : 0 ≤ K)
    (hs : width d η m ≤ 1 / 10) (hsmall : (320 + K) * width d η m ≤ 1 / 2)
    (hdist : ∀ j, ∀ᵐ h ∂π, ∃ A : Space ≃ₗ[ℝ] Space,
      (∀ w, A w ∈ Λ j ↔ w ∈ Λ (act j h)) ∧
      (∀ w, ThreeBoxGuard.Distort (width d η m) ‖w‖ ‖A w‖)) :
    let S := {j | ‖z j‖ ≤ b}
    let W := {j | ‖z j‖ ≤ b ∧ uniqueLines (Λ j) (v j) (z j)}
    let Z := fun j => observed b (Λ j) (v j) (z j)
    ∀ (_hS : MeasurableSet S) (_hW : MeasurableSet W) (_hZ : Measurable Z)
    (_hball : Sandwich d K η m (ν.real S) (width d η m))
    (_href : ∀ A : Set Point, MeasurableSet A →
      A ⊆ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) →
      μ.real (W ∩ Z ⁻¹' A) = m * volume.real A)
    (_hD : Measurable D) (_ha : Measurable (Function.uncurry act))
    (_hinv : ∀ᵐ h ∂π, MeasurePreserving (fun x => act x h) μ μ)
    (_hk : IsCompact {x | D x ≤ 2 * H})
    (_hmove : ∀ x, ∀ᵐ h ∂π, D (act x h) ≤ H → D x ≤ 2 * H)
    (_htail : μ.real {x | H < D x} ≤ τ)
    (_herr : τ + E ≤ K * (η * width d η m ^ (-loss d)))
    (_hcompact : ∀ A : Box,
      let U := (W ∩ Z ⁻¹' core A (width d η m)).indicator (1 : X → ℝ)
      HasCompactSupport (smooth π act (cut D H U)) →
      |(∫ x, smooth π act (cut D H U) x ∂ν) -
       (∫ x, smooth π act (cut D H U) x ∂μ)| ≤ E)
    (B : Box) (C : Set Point) (_hlo : B.interior ⊆ C) (_hhi : C ⊆ B.closed),
    0 < ν.real S ∧
    |ν.real (S ∩ Z ⁻¹' C) / ν.real S - B.vol| ≤ 7 * ((320 + K) * width d η m) := by
  intro S W Z hS hW hZ hball href hD ha hinv hk hmove htail herr hcompact B C hlo hhi
  refine ThreeBoxTransfer.discrepancy hd hη hm hK hs hsmall hS hW hZ hball href ?_
    hD ha hinv hk hmove htail herr hcompact B C hlo hhi
  intro A j
  filter_upwards [hdist j] with h hh
  obtain ⟨T, hT, hδ⟩ := hh
  rintro ⟨⟨ht, hu⟩, hi⟩
  have hcore : coordinates b (v (act j h)) (z (act j h)) ∈ core A (width d η m) := by
    change observed b _ _ _ ∈ core A (width d η m) at hi
    unfold observed at hi
    rw [if_pos hu] at hi
    exact hi
  have hr := reselect T (hf (act j h)) (hf j) hT (hc j) hb ht (width_pos hη hm) hs hδ hcore
  exact ⟨hr.1.le, hr.2.2⟩

end
end GrossCrossings.Directional.ThreeBoxLattice
