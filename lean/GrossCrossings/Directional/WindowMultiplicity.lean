import GrossCrossings.Directional.WindowRigidity
import GrossCrossings.Directional.WindowCount
import GrossCrossings.Directional.WindowFrames
import GrossCrossings.Directional.WindowSigned

/-!
# The exact multiplicity in the determinant slice

This count starts with actual vectors of a discrete full-rank lattice.
No hypothesis about the number of lines, primitivity or independence
of the counted determinant-one tuples is needed.
-/

namespace GrossCrossings.Directional.WindowMultiplicity

open MeasureTheory Module WindowBasis WindowCount
open scoped Classical

noncomputable section

variable {n : ℕ} [NeZero n] {L : Submodule ℤ (E n)} [DiscreteTopology L] [IsZLattice ℝ L]

def full (L : Submodule ℤ (E n)) (b : ℝ) : Prop :=
  ∃ v : Fin n → E n, (∀ i, v i ∈ L) ∧ LinearIndependent ℝ v ∧ ∀ i, ‖v i‖ ≤ b

def slice (L : Submodule ℤ (E n)) (e : OrthonormalBasis (Fin n) ℝ (E n)) (b : ℝ) :=
  {w : Fin n → E n // (∀ i, w i ∈ L) ∧ (∀ i, ‖w i‖ ≤ b) ∧ e.toBasis.det w = 1}

theorem card (e : OrthonormalBasis (Fin n) ℝ (E n)) {b : ℝ}
    (hu : ZLattice.covolume L = 1) (hb : b ^ n < 2 / Real.sqrt 3) :
    Nat.card (slice L e b) = if full L b then 2 ^ (n - 1) * n.factorial else 0 := by
  split
  next h =>
    obtain ⟨v,hv,hi,hs⟩ := h
    have hb' : b ^ n < 2 := hb.trans (by
      rw [div_lt_iff₀ (by positivity : 0 < Real.sqrt 3)]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3])
    obtain ⟨B, hB⟩ := WindowIntegral.short_basis hu hv hi hs hb'
    have hshort : ∀ i, ‖(B i : E n)‖ ≤ b := fun i => by rw [hB]; exact hs i
    have hlines : ∀ x : L, ‖(x : E n)‖ ≤ b → ∃ j, ∃ c : ℝ, (x : E n) = c • (B j : E n) := by
      intro x hx
      obtain ⟨j,c,hc⟩ := WindowRigidity.lines hu hb v hv hi hs x x.property hx
      exact ⟨j, c, by rw [hB, hc]⟩
    have habs : |e.toBasis.det (fun i => (B i : E n))| = 1 := by
      have h := WindowIntegral.volume_eq e B (fun i => (B i : E n)) (fun i => (B i).property)
      change _ = ZLattice.covolume L * |(B.det B : ℝ)| at h
      simpa [hu, Basis.det_self] using h
    let eqv := (WindowSigned.orderedEquiv e.toBasis B b 1 hshort hlines).trans
      (WindowFrames.orderedEquiv e.toBasis b 1 hu one_ne_zero hb')
    unfold slice
    rw [← Nat.card_congr eqv]
    change Nat.card {u : Choices n // orientation u.1 u.2 *
      e.toBasis.det (fun i => (B i : E n)) = 1} = _
    have hsign (x : ℝ) (hx : |x| = 1) : x = 1 ∨ x = -1 := by
      rcases le_total 0 x with hn | hn
      · exact Or.inl ((abs_of_nonneg hn).symm.trans hx)
      · rw [abs_of_nonpos hn] at hx
        exact Or.inr (neg_eq_iff_eq_neg.mp hx)
    rcases hsign _ habs with h | h
    · simp only [h, mul_one]
      rw [Nat.card_eq_fintype_card]
      exact positive n (NeZero.pos n)
    · simp only [h, mul_neg, mul_one, neg_eq_iff_eq_neg]
      rw [Nat.card_eq_fintype_card]
      exact negative n (NeZero.pos n)
  next h =>
    have : IsEmpty (slice L e b) := by
      constructor
      rintro ⟨w, hw, hs, he⟩
      exact h ⟨w, hw, (e.toBasis.is_basis_iff_det.mpr (he.symm ▸ isUnit_one)).1, hs⟩
    exact Nat.card_of_isEmpty

/-- Averaging the slice count recovers the full-rank probability,
for any ensemble where the event is measurable. -/
theorem integral {Ω : Type*} [MeasurableSpace Ω] (Λ : Ω → Submodule ℤ (E n))
    [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)]
    (e : OrthonormalBasis (Fin n) ℝ (E n)) {b : ℝ} (hb : b ^ n < 2 / Real.sqrt 3)
    (μ : Measure Ω) [IsFiniteMeasure μ] (hu : ∀ᵐ ω ∂μ, ZLattice.covolume (Λ ω) = 1)
    (hm : MeasurableSet {ω | full (Λ ω) b}) :
    (∫ ω, (Nat.card (slice (Λ ω) e b) : ℝ) ∂μ) =
      μ.real {ω | full (Λ ω) b} * (2 ^ (n - 1) * n.factorial : ℝ) := by
  rw [← smul_eq_mul, ← setIntegral_const, ← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards [hu] with ω h
  rw [card e h hb]
  by_cases hfull : full (Λ ω) b <;> simp [Set.indicator, hfull]

end

end GrossCrossings.Directional.WindowMultiplicity
