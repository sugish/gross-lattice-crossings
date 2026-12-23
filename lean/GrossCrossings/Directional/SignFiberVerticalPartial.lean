import GrossCrossings.Directional.SignFiberVerticalSieve
import GrossCrossings.Directional.SignFiberSignedCRT

/-!
# Vertical arcs after simultaneous free-sign exclusions

Split each forced sample into the chosen local values and a full Cartesian
product on the complement. Its exact normalized sum reduces the analytic
input of the sieve to a translated single-grid estimate. Signed CRT
identifies unrestricted tuples with primitive pairs at the product modulus.
No estimate for any conditioned sample is assumed.
-/

namespace GrossCrossings.Directional.SignFiberVerticalPartial

open Finset Real SignFiberIndependence SignFiberVerticalSieve SignFiberGrid
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]

/-- A tuple over the forced coordinates includes its local membership proofs. -/
abbrev Choices (E : ∀ i, Finset (Ω i)) (F : Finset ι) :=
  ∀ i : ↥F, ↥(E i.val)

/-- The complementary coordinates are wholly unrestricted. -/
abbrev Rest (Ω : ι → Type*) (F : Finset ι) :=
  ∀ i : ↥Fᶜ, Ω i.val

/-- Partition the forced sample exactly, preserving multiplicities. -/
def join (E : ∀ i, Finset (Ω i)) (F : Finset ι) :
    Choices E F × Rest Ω F ≃ ↥(forced E F) where
  toFun z := ⟨fun i => if hi : i ∈ F then (z.1 ⟨i, hi⟩).val
      else z.2 ⟨i, mem_compl.mpr hi⟩, by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [dif_pos hi]
    exact (z.1 ⟨i, hi⟩).property⟩
  invFun x := (fun i => ⟨x.val i.val,
    (mem_filter.mp ((mem_filter.mp x.property).2 i.property)).2⟩, fun i => x.val i.val)
  left_inv z := by
    refine Prod.ext ?_ ?_
    · funext i
      apply Subtype.ext
      exact dif_pos i.property
    · funext i
      exact dif_neg (mem_compl.mp i.property)
  right_inv x := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ F
    · exact dif_pos hi
    · exact dif_neg hi

private theorem freq_univ {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P] :
    freq univ P = (∑ x, if P x then (1 : ℝ) else 0) / Fintype.card A := by
  rw [freq, ← sum_filter, card_univ]
  simp

private theorem freq_equiv {A B : Type*} [Fintype B] (S : Finset A)
    (e : B ≃ ↥S) (P : A → Prop) [DecidablePred P] :
    freq S P = freq univ (fun z : B => P (e z).val) := by
  rw [freq_univ, ← Fintype.card_congr e.symm, Fintype.card_coe]
  rw [show (∑ z : B, if P (e z).val then (1 : ℝ) else 0) =
    ∑ x : ↥S, if P x.val then (1 : ℝ) else 0 from
      e.sum_comp (fun x => if P x.val then (1 : ℝ) else 0)]
  rw [sum_coe_sort S (fun x => if P x then (1 : ℝ) else 0), ← sum_filter]
  simp [freq]

/-- Every constrained assignment has the same number of completions, also
when the complementary index set is empty. -/
theorem forced_average (E : ∀ i, Finset (Ω i)) (F : Finset ι)
    (P : (∀ i, Ω i) → Prop) [DecidablePred P] :
    freq (forced E F) P =
      (∑ x : Choices E F, freq univ (fun y : Rest Ω F => P (join E F (x, y)).val)) /
        Fintype.card (Choices E F) := by
  rw [freq_equiv _ (join E F), freq_univ, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, mul_comm, ← div_div]
  simp_rw [freq_univ]
  rw [← sum_div]

/-- Uniform bounds on the unrestricted complementary tuples, with the
other values held fixed, suffice for the sieve. -/
theorem partial_of_rest (E : ∀ i, Finset (Ω i)) (hE : ∀ i, (E i).Nonempty)
    (P : (∀ i, Ω i) → Prop) [DecidablePred P] (N : ι → ℕ) (v : ℝ)
    (h : ∀ (F : Finset ι) (x : Choices E F),
      |freq univ (fun y : Rest Ω F => P (join E F (x, y)).val) - v| ≤
        4 / √((∏ i ∈ Fᶜ, N i : ℕ) : ℝ)) :
    PartialBounds E P N v := by
  intro F
  have hn : Nonempty (Choices E F) :=
    ⟨fun i => ⟨(hE i.val).choose, (hE i.val).choose_spec⟩⟩
  have hc : 0 < (Fintype.card (Choices E F) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr hn
  rw [forced_average, div_sub' hc.ne', abs_div, abs_of_pos hc, div_le_iff₀ hc,
    ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa [mul_comm] using sum_le_sum (s := univ) (fun x _ => h F x)

open SignFiberJordan SignQuadruples

omit [Fintype ι] [DecidableEq ι] in
/-- The zero row already contributes at least one primitive point. -/
theorem free_nonempty (N : ι → ℕ) (hN : ∀ i, 0 < N i) (i : ι) :
    (freeSigns (vertical N) i).Nonempty := by
  rw [← Finset.card_pos, count_free N hN, SignFiberPrimitive.card_eq_freeCount (hN i),
    SignFiberLocal.freeCount]
  exact Nat.add_pos_left (Nat.totient_pos.mpr (hN i)) _

/-- Signed vertical sum of the complete tuple. -/
def total (N : ι → ℕ) (σ : ι → Bool) (t : AddCircle (1 : ℝ)) (x : ∀ i, Point (N i)) :=
  SignFiberCRT.vertical t (fun i => ordinate (x i)) σ

/-- The fixed coordinates contribute only a translation of the complementary sum. -/
theorem total_join (N : ι → ℕ) (σ : ι → Bool) (t : AddCircle (1 : ℝ))
    (E : ∀ i, Finset (Point (N i))) (F : Finset ι)
    (x : Choices E F) (y : Rest (fun i => Point (N i)) F) :
    total N σ t (join E F (x,y)).val =
      (t + ∑ i : ↥F, sign (σ i.val) • ordinate (x i).val) +
        total (fun i : ↥Fᶜ => N i.val) (fun i => σ i.val) 0 y := by
  unfold total SignFiberCRT.vertical
  rw [zero_add, add_assoc, ← sum_add_sum_compl F, ← sum_coe_sort F, ← sum_coe_sort Fᶜ]
  congr 2
  · refine sum_congr rfl fun i _ => ?_
    simp only [join, Equiv.coe_fn_mk, dif_pos i.property]
  · refine sum_congr rfl fun i _ => ?_
    simp only [join, Equiv.coe_fn_mk, dif_neg (mem_compl.mp i.property)]

open SignFiberArcCount

/-- A vertical projection carrying uniform tuples to primitive pairs can
be tested by any translated closed arc, including radius zero. -/
theorem arc_of_equiv {B : Type*} [Fintype B] {m : ℕ} (hm : 0 < m)
    (b : B → AddCircle (1 : ℝ)) (e : B ≃ Point m)
    (he : ∀ y, ordinate (e y) = b y)
    (t : AddCircle (1 : ℝ)) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    |freq univ (fun y => ‖t + b y‖ ≤ a) - 2 * a| ≤ 4 / √(m : ℝ) := by
  let u : ℝ := AddCircle.equivIco 1 0 t
  have hu : (u : AddCircle (1 : ℝ)) = t := AddCircle.coe_equivIco
  have hp := SignFiberMobius.vertical_probability hm (fun j => |shifted m u j| ≤ a)
    (v := 2 * a) (centered_subgrid_count hm u ha ha')
  let P (x : ℕ × ℕ) := |shifted m u x.2| ≤ a
  have hq : freq univ (fun y => ‖t + b y‖ ≤ a) = freq (primitivePairs m) P := by
    rw [freq_equiv _ e]
    unfold freq
    congr 3
    apply filter_congr
    intro y _
    rw [← hu, ← he y, ordinate, ← AddCircle.coe_add, AddCircle.norm_eq]
    simp only [P, shifted, inv_one, one_mul, mul_one]
  rw [hq]
  exact hp

open SignFiberSignedCRT

/-- For any nonempty local constraints, a translated arc on the forced
sample has the discrepancy bound of the unrestricted complement. -/
theorem partial_arcs_of_nonempty (N : ι → ℕ) (hN : ∀ i, 0 < N i)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) (σ : ι → Bool)
    (t : AddCircle (1 : ℝ)) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    ∀ E : ∀ i, Finset (Point (N i)), (∀ i, (E i).Nonempty) →
      PartialBounds E (fun x => ‖total N σ t x‖ ≤ a) N (2 * a) := by
  intro E hE
  refine partial_of_rest E hE _ N (2 * a) ?_
  intro F x
  let M (i : ↥Fᶜ) := N i.val
  let τ (i : ↥Fᶜ) := σ i.val
  have hp : ∀ i, 0 < M i := fun i => hN i.val
  have hcop : Pairwise (fun i j => (M i).Coprime (M j)) :=
    fun _ _ hij => hc (fun h => hij (Subtype.ext h))
  have hm : 0 < ∏ i : ↥Fᶜ, N i.val := prod_pos fun i _ => hN i.val
  simp_rw [total_join]
  rw [← prod_coe_sort Fᶜ N]
  exact arc_of_equiv hm _ (signedEquiv M hp hcop τ) (ordinate_signedEquiv M hp hcop τ) _ ha ha'

/-- Arbitrary nonempty proper local exclusions with individual error costs.
Only the uniform local probabilities enter this bound. -/
theorem avoiding_product (N : ι → ℕ) (hN : ∀ i, 0 < N i)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) (σ : ι → Bool)
    (t : AddCircle (1 : ℝ)) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2)
    (E : ∀ i, Finset (Point (N i))) (hE : ∀ i, (E i).Nonempty) (hα : ∀ i, alpha E i < 1) :
    |freq (avoiding E) (fun x => ‖total N σ t x‖ ≤ a) - 2 * a| ≤
      (4 / √((∏ i, N i : ℕ) : ℝ)) * ∏ i, ((1 + alpha E i * √(N i : ℝ)) / (1 - alpha E i)) := by
  let inst : ∀ i, Nonempty (Point (N i)) := fun i => point_nonempty (hN i)
  exact product_bound E _ N hN hα (partial_arcs_of_nonempty N hN hc σ t ha ha' E hE)

/-- Forcing any subset of signs to be free needs only positive moduli. -/
theorem partial_arcs (N : ι → ℕ) (hN : ∀ i, 0 < N i)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) (σ : ι → Bool)
    (t : AddCircle (1 : ℝ)) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    PartialBounds (freeSigns (vertical N)) (fun x => ‖total N σ t x‖ ≤ a) N (2 * a) :=
  partial_arcs_of_nonempty N hN hc σ t ha ha' _ (free_nonempty N hN)

/-- Arc estimate on the full grid with all free signs excluded. -/
theorem avoiding_arcs (N : ι → ℕ) (hN : ∀ i, 3 ≤ N i)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) (σ : ι → Bool)
    (t : AddCircle (1 : ℝ)) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    |freq (avoiding (freeSigns (vertical N))) (fun x => ‖total N σ t x‖ ≤ a) - 2 * a| ≤
      4 * 3 ^ Fintype.card ι / √((∏ i, N i : ℕ) : ℝ) :=
  vertical_bound N hN _ (partial_arcs N (fun i => lt_of_lt_of_le (by decide) (hN i)) hc σ t ha ha')

open MeasureTheory SignFiberArc
open scoped ENNReal

/-- Uniform probability on the retained tuples, as a measure on the
original product space. -/
def sample (N : ι → ℕ) : Measure (∀ i, Point (N i)) :=
  let S := avoiding (freeSigns (vertical N))
  (S.card : ℝ≥0∞)⁻¹ • Measure.count.restrict (↑S : Set (∀ i, Point (N i)))

theorem sample_probability (N : ι → ℕ) (hN : ∀ i, 3 ≤ N i) :
    IsProbabilityMeasure (sample N) := by
  have hpos := avoiding_pos N hN
  constructor
  simp only [sample, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Measure.count_apply_finset, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)

theorem sample_real (N : ι → ℕ) (P : (∀ i, Point (N i)) → Prop) [DecidablePred P] :
    (sample N).real {x | P x} = freq (avoiding (freeSigns (vertical N))) P := by
  let S := avoiding (freeSigns (vertical N))
  have he : {x | P x} ∩ (↑S : Set (∀ i, Point (N i))) = ↑(S.filter P) := by
    ext x
    simp [and_comm]
  dsimp only [S] at he
  simp only [sample, Measure.real_def, Measure.smul_apply,
    Measure.restrict_apply (Set.to_countable _).measurableSet, he,
    Measure.count_apply_finset, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, freq, div_eq_inv_mul]

/-- The arc input for the section integral, for any translated signed sum. -/
theorem sample_arcBound (N : ι → ℕ) (hN : ∀ i, 3 ≤ N i)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) (σ : ι → Bool)
    (t : AddCircle (1 : ℝ)) {h : ℝ} (hh : h ≤ 1 / 2) :
    ArcBound (sample N) (fun x => ‖total N σ t x‖) h
      (4 * 3 ^ Fintype.card ι / √((∏ i, N i : ℕ) : ℝ)) := by
  intro a ha
  simp only [abs_of_nonneg (norm_nonneg _)]
  rw [sample_real N (fun x => ‖total N σ t x‖ ≤ a)]
  exact avoiding_arcs N hN hc σ t ha.1 (ha.2.trans hh)

/-- The section integral for arbitrary pairwise coprime input moduli.
Its error is uniform in the sign row, translation and moment order. -/
theorem sample_profile (N : ι → ℕ) (hN : ∀ i, 3 ≤ N i)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) (σ : ι → Bool)
    (t : AddCircle (1 : ℝ)) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 2)
    {z : ℝ} (hz : 0 < z) {r : ℕ} (hr : 0 < r) :
    |(∫ x, profile z r (‖total N σ t x‖ / h) ∂sample N) -
      h * ∫ y in (-1 : ℝ)..1, profile z r y| ≤
      4 * 3 ^ Fintype.card ι / √((∏ i, N i : ℕ) : ℝ) := by
  let hμ := sample_probability N hN
  exact vertical_compare (measurable_of_countable _) hh hz hr (sample_arcBound N hN hc σ t hh')

end
end GrossCrossings.Directional.SignFiberVerticalPartial
