import GrossCrossings.Directional.SignFiberHorizontal
import GrossCrossings.Directional.SignFiberHaarReplacement
import GrossCrossings.Directional.SignFiberArcCount
import GrossCrossings.Directional.SignFiberHorizontalRate
import GrossCrossings.Directional.CrossDilates

/-!
# Horizontal sign pairs on independent finite inputs

A coordinate shuffle proves independence of complementary block sums.
Only univariate arc counts remain in the first and second moment estimates.
The final section derives those counts for the coprime residue law, allowing
multiplicities in the original sample space.
-/

namespace GrossCrossings.Directional.SignFiberSignPairs

open MeasureTheory Metric Finset SignFiberHorizontal SignFiberHaarPair SignFiberHaarReplacement
noncomputable section

open SignFiberAgreement

/-- Ordered sign pairs with exactly k agreements, including k = 0 and k = j. -/
theorem agreement_count (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    #{z : (ι → Bool) × (ι → Bool) | (agreement z.1 z.2).card = k} =
      2 ^ Fintype.card ι * (Fintype.card ι).choose k := by
  simpa only [mem_powersetCard, subset_univ, true_and, card_powersetCard, card_univ,
    Fintype.card_fun, Fintype.card_bool] using event_count (powersetCard k (univ : Finset ι))

open scoped ENNReal Classical

section Empirical

variable {X : Type*} [Fintype X] {S : Type*} [MeasurableSpace S]
  [MeasurableSingletonClass S]

/-- The probability law obtained by listing every finite input once. -/
def empirical (f : X → S) : Measure S :=
  (Fintype.card X : ℝ≥0∞)⁻¹ • Measure.sum (fun u => Measure.dirac (f u))

theorem real_empirical (f : X → S) {E : Set S} (hE : MeasurableSet E) :
    (empirical f).real E = (∑ u, if f u ∈ E then (1 : ℝ) else 0) / Fintype.card X := by
  rw [empirical, Measure.real_def, Measure.smul_apply, smul_eq_mul,
    Measure.sum_apply _ hE, tsum_fintype, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum, div_eq_mul_inv, mul_comm]
  · congr 1
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : f u ∈ E <;> simp [Measure.dirac_apply, hu]
  · intro u _
    by_cases hu : f u ∈ E <;> simp [Measure.dirac_apply, hu]

instance empirical_probability [Nonempty X] (f : X → S) :
    IsProbabilityMeasure (empirical f) := by
  rw [isProbabilityMeasure_iff_real, real_empirical f MeasurableSet.univ]
  simp

theorem prod_empirical (f g : X → Circle) :
    (empirical f).prod (empirical g) = empirical (fun z : X × X => (f z.1, g z.2)) := by
  unfold empirical
  rw [Measure.prod_smul_right, Measure.prod_smul_left, Measure.prod_sum, smul_smul,
    Fintype.card_prod, Nat.cast_mul, ← sq, ← sq, ENNReal.inv_pow]
  simp only [Measure.dirac_prod_dirac]

end Empirical

section Shuffle

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]

/-- Exchange the coordinates outside J between two independent copies. -/
def shuffle (J : Finset ι) :
    ((∀ i, Ω i) × (∀ i, Ω i)) ≃ ((∀ i, Ω i) × (∀ i, Ω i)) where
  toFun z := (fun i => if i ∈ J then z.1 i else z.2 i,
              fun i => if i ∈ J then z.2 i else z.1 i)
  invFun z := (fun i => if i ∈ J then z.1 i else z.2 i,
               fun i => if i ∈ J then z.2 i else z.1 i)
  left_inv z := by
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ J <;> simp [hi]
  right_inv z := by
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ J <;> simp [hi]

/-- A signed sum on the specified block of the internal horizontal coordinates. -/
def partialSum (x : ∀ i, Ω i → Circle) (a : ι → Bool) (J : Finset ι)
    (u : ∀ i, Ω i) : Circle :=
  block (fun i => x i (u i)) a J

omit [∀ i, Nonempty (Ω i)] in
/-- The complete joint histogram of the two complementary signed sums factors.
The identity counts each tuple with multiplicity, including repeated residues. -/
theorem shuffle_sum (x : ∀ i, Ω i → Circle) (a : ι → Bool) (J : Finset ι)
    (f : Circle × Circle → ℝ) :
    (∑ z : (∀ i, Ω i) × (∀ i, Ω i),
      f (partialSum x a J z.1, partialSum x a Jᶜ z.2)) =
      (∑ u, f (partialSum x a J u, partialSum x a Jᶜ u)) * Fintype.card (∀ i, Ω i) := by
  let g (u : ∀ i, Ω i) := f (partialSum x a J u, partialSum x a Jᶜ u)
  calc
    _ = ∑ z : (∀ i, Ω i) × (∀ i, Ω i), g ((shuffle J z).1) := by
      refine sum_congr rfl fun z _ => ?_
      have h (K : Finset ι) (u v : ∀ i, Ω i) (he : ∀ i ∈ K, u i = v i) :
          partialSum x a K u = partialSum x a K v := by
        unfold partialSum block
        exact sum_congr rfl fun i hi => by simp only [he i hi]
      have h₁ := h J z.1 (shuffle J z).1 (fun i hi => by simp [shuffle, hi])
      have h₂ := h Jᶜ z.2 (shuffle J z).1
        (fun i hi => by simp [shuffle, mem_compl.mp hi])
      unfold g
      rw [h₁, h₂]
    _ = ∑ z : (∀ i, Ω i) × (∀ i, Ω i), g z.1 :=
      (shuffle J).sum_comp (fun z => g z.1)
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_comm]
      simp only [sum_const, card_univ, nsmul_eq_mul, g, mul_comm]

end Shuffle

private theorem indicator_div (P : Prop) (d e : Decidable P) (q : ℝ) :
    (@ite ℝ P d (1/q) 0) = (@ite ℝ P e 1 0) / q := by
  rw [Subsingleton.elim e d, ite_div, zero_div]

section Application

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]

/-- Uniform sampling on one input tuple has the same joint probabilities as
independently sampling the two complementary block sums. -/
theorem block_independence (x : ∀ i, Ω i → Circle) (a : ι → Bool) (J : Finset ι)
    {E : Set (Circle × Circle)} (hE : MeasurableSet E) :
    ((empirical (partialSum x a J)).prod (empirical (partialSum x a Jᶜ))).real E =
      (∑ u, if (partialSum x a J u, partialSum x a Jᶜ u) ∈ E then (1 : ℝ) else 0) /
        Fintype.card (∀ i, Ω i) := by
  have h : (Fintype.card (∀ i, Ω i) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [prod_empirical, real_empirical _ hE, shuffle_sum x a J (fun z => if z ∈ E then 1 else 0),
    Fintype.card_prod, Nat.cast_mul, mul_div_mul_right _ _ h]

/-- Single-arc discrepancy for one signed sum at a time. Only blocks strictly
larger than a quarter are needed, and this includes the full block when ι is nonempty. -/
def LargeBlocks (x : ∀ i, Ω i → Circle) (ε : ℝ) : Prop :=
  ∀ (a : ι → Bool) (J : Finset ι), Fintype.card ι / 4 < J.card →
    ArcError (empirical (partialSum x a J)) ε

/-- All internal sign rows which hit the given translated horizontal arc. -/
def hits (x : ∀ i, Ω i → Circle) (c : Circle) (ℓ : ℝ) : (∀ i, Ω i) → Finset (ι → Bool) :=
  passing (fun (t : ∀ i, Ω i) i => x i (t i)) (fun y => y ∈ closedBall c (ℓ/2))

variable [Nonempty ι] {x : ∀ i, Ω i → Circle} {ℓ ε : ℝ}

/-- Discharge the two-row hypothesis for a product of arbitrary finite local inputs.
The only analytic assumption is univariate and does not mention any pair of rows. -/
theorem local_of_arc_error (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 1)
    (h : LargeBlocks x ε) (c : Circle) :
    Local univ (fun _ => 1 / (Fintype.card (∀ i, Ω i) : ℝ))
      (hits x c ℓ) ℓ ε (4 * ε) := by
  unfold hits
  refine local_of_blocks (s := univ) (p := fun _ => 1 / (Fintype.card (∀ i, Ω i) : ℝ))
    (ℓ := ℓ) (ε₁ := ε) (ε₂ := 4 * ε)
    (fun (t : ∀ i, Ω i) i => x i (t i)) (fun y => y ∈ closedBall c (ℓ/2)) ?_ ?_
  · intro a
    have hu : Fintype.card ι / 4 < (univ : Finset ι).card := by
      rw [card_univ]
      exact Nat.div_lt_self Fintype.card_pos (by decide)
    have h₁ := h a univ hu c (ℓ/2)
    rw [real_empirical _ measurableSet_closedBall, Measure.real_def, AddCircle.volume_closedBall,
      show 2 * (ℓ / 2) = ℓ by ring, min_eq_right hℓ', ENNReal.toReal_ofReal hℓ, sum_div] at h₁
    refine le_trans (le_of_eq ?_) h₁
    congr 2
    refine sum_congr rfl fun u _ => ?_
    unfold partialSum
    exact indicator_div _ _ _ _
  · intro a J hJ hJ'
    have h₂ := joint_arc_error (a := c) (b := c) hℓ hℓ' (h a J hJ) (h a Jᶜ hJ')
    rw [block_independence _ _ _ (measurable_event c c ℓ), sum_div] at h₂
    refine le_trans (le_of_eq ?_) h₂
    congr 2
    refine sum_congr rfl fun u _ => ?_
    simp only [partialSum, event, Set.mem_ofPred_eq]
    exact indicator_div _ _ _ _

/-- The two absolute moment bounds of §4, including every translated closed arc
of length zero or one. The exceptional-pair term uses the actual sign-row count. -/
theorem moments_of_arcs (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 1)
    (h : LargeBlocks x ε) (c : Circle) :
    let X := fun u => (hits x c ℓ u).card / (2 : ℝ) ^ Fintype.card ι
    |(∑ u, X u) / Fintype.card (∀ i, Ω i) - ℓ| ≤ ε ∧
    |(∑ u, (X u)^2) / Fintype.card (∀ i, Ω i) - ℓ^2| ≤
      4 * ε + 2 * (8/9 : ℝ) ^ Fintype.card ι := by
  have hε : 0 ≤ ε :=
    (abs_nonneg _).trans (h (fun _ => true) univ (by
      rw [card_univ]
      exact Nat.div_lt_self Fintype.card_pos (by decide)) c 0)
  have h' := moments (H := hits x c ℓ) (s := univ)
    (p := fun _ => 1 / (Fintype.card (∀ i, Ω i) : ℝ)) (fun _ _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div,
      div_self (by exact_mod_cast Fintype.card_pos.ne')]) hℓ hℓ' (by positivity)
    (local_of_arc_error hℓ hℓ' h c)
  simpa only [sum_div, div_mul_eq_mul_div, one_mul] using h'

/-- Ordered choices without collisions for any number of internal signs and
any order r, with just the single-block arc hypothesis. -/
theorem distinct_of_arcs (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 1)
    (h : LargeBlocks x ε) (c : Circle) (r : ℕ) :
    |(∑ u, ((hits x c ℓ u).card.descFactorial r : ℝ) /
      ((2 : ℝ) ^ Fintype.card ι) ^ r) / Fintype.card (∀ i, Ω i) - ℓ ^ r| ≤
      (r : ℝ) * ((r : ℝ) - 1) / (2 * 2 ^ Fintype.card ι) +
      (r : ℝ) * Real.sqrt (4 * ε + 2 * (8/9 : ℝ) ^ Fintype.card ι + 2 * ℓ * ε) := by
  have hε : 0 ≤ ε :=
    (abs_nonneg _).trans (h (fun _ => true) univ (by
      rw [card_univ]
      exact Nat.div_lt_self Fintype.card_pos (by decide)) c 0)
  have h' := distinct (H := hits x c ℓ) (s := univ)
    (p := fun _ => 1 / (Fintype.card (∀ i, Ω i) : ℝ)) (fun _ _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div,
      div_self (by exact_mod_cast Fintype.card_pos.ne')]) hℓ hℓ' (by positivity)
    (local_of_arc_error hℓ hℓ' h c) r
  simpa only [sum_div, div_mul_eq_mul_div, one_mul] using h'

end Application

section Arithmetic

open ArithmeticFunction SignFiberArcCount SignFiberHorizontalRate

/-- The horizontal residue set for modulus Q and a divisor D of Q. -/
def residues (Q D : ℕ) : Finset ℕ := (range Q).filter fun i => i.Coprime D

variable {Q D : ℕ}

private theorem periods (D k : ℕ) :
    (residues (k * D) D).card = k * D.totient := by
  induction k with
  | zero => simp [residues]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul, ← ih]
    have hr : range (k * D + D) = range (k * D) ∪ Ico (k * D) (k * D + D) := by
      rw [range_eq_Ico, range_eq_Ico, Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)]
    unfold residues
    rw [hr, filter_union, card_union_of_disjoint]
    · congr 1
      simp_rw [Nat.coprime_comm (m := D)]
      exact Nat.filter_coprime_Ico_eq_totient D _
    · refine disjoint_left.mpr fun i hi hi' => ?_
      exact (not_lt_of_ge (mem_Ico.mp (mem_filter.mp hi').1).1)
        (mem_range.mp (mem_filter.mp hi).1)

/-- The exact normalization of the coprime residue law. -/
theorem card_residues (hd : D ∣ Q) :
    (residues Q D).card = Q / D * D.totient := by
  simpa only [Nat.div_mul_cancel hd] using periods D (Q / D)

private theorem multiples (hQ : 0 < Q) {d : ℕ} (hd : d ∣ Q) (f : ℕ → ℝ) :
    CrossDilates.column (range Q) id f d = ∑ i ∈ range (Q/d), f (d*i) := by
  have hp := Nat.pos_of_dvd_of_pos hd hQ
  have step (i : ℕ) : d * i < Q ↔ i < Q / d := by
    conv_rhs => rw [← Nat.mul_lt_mul_left hp, Nat.mul_div_cancel' hd]
  rw [CrossDilates.column, ← sum_filter]
  symm
  refine sum_bij (fun i _ => d * i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr ((step i).mpr (mem_range.mp hi)), dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h
  · intro i hi
    obtain ⟨hi, hdiv⟩ := mem_filter.mp hi
    change d ∣ i at hdiv
    obtain ⟨j,rfl⟩ := hdiv
    exact ⟨j, mem_range.mpr ((step j).mp (mem_range.mp hi)), rfl⟩

private theorem squarefree_count (hD : 0 < D) :
    (D.divisors.filter Squarefree).card ≤ 2 ^ D.primeFactors.card := by
  rw [← card_powerset]
  refine card_le_card_of_injOn Nat.primeFactors ?_ ?_
  · intro d hd
    exact mem_powerset.mpr (Nat.primeFactors_mono
      (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) hD.ne')
  · intro a ha b hb he
    have h := congrArg (fun T : Finset ℕ => ∏ p ∈ T, p) he
    simpa only [Nat.prod_primeFactors_of_squarefree (mem_filter.mp ha).2,
      Nat.prod_primeFactors_of_squarefree (mem_filter.mp hb).2] using h

/-- Each divisor subgrid incurs at most one endpoint error. Möbius inversion
charges only squarefree divisors and does not require D itself to be squarefree. -/
theorem residue_error (hQ : 0 < Q) (hd : D ∣ Q) (P : ℕ → Prop) [DecidablePred P]
    {v : ℝ} (hgrid : ∀ d ∈ Q.divisors,
      |(((range (Q/d)).filter fun i => P (d*i)).card : ℝ) - ((Q/d : ℕ) : ℝ) * v| ≤ 1) :
    |(((residues Q D).filter P).card : ℝ) - v * (↑(Q/D * D.totient) : ℝ)| ≤
      (2 : ℝ)^D.primeFactors.card := by
  let f (i : ℕ) := (if P i then (1 : ℝ) else 0) - v
  have hD := Nat.pos_of_dvd_of_pos hd hQ
  have h : (∑ i ∈ residues Q D, f i) =
      (((residues Q D).filter P).card : ℝ) - v * (↑(Q/D * D.totient) : ℝ) := by
    unfold f
    rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, mul_one, card_residues hd, mul_comm _ v]
  rw [← h, residues, sum_filter]
  change |CrossDilates.partners (range Q) id f D| ≤ _
  rw [CrossDilates.expand_coprime _ _ _ hD,
    ← sum_filter_of_ne (p := Squarefree) (by
      intro d _ hne
      by_contra hn
      exact hne (by simp only [moebius_eq_zero_of_not_squarefree hn, Int.cast_zero, zero_mul]))]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ D.divisors.filter Squarefree, (1 : ℝ) := by
      refine sum_le_sum fun d hmem => ?_
      have hdq := (Nat.dvd_of_mem_divisors (mem_filter.mp hmem).1).trans hd
      rw [abs_mul, multiples hQ hdq]
      have hμ : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
      refine (mul_le_of_le_one_left (abs_nonneg _) hμ).trans ?_
      unfold f
      rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
        nsmul_eq_mul, mul_one, card_range]
      exact hgrid d (Nat.mem_divisors.mpr ⟨hdq, hQ.ne'⟩)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast squarefree_count hD

/-- Uniform law on the coprime residue grid, with one atom per numerator. -/
def residueLaw (Q D : ℕ) : Measure Circle :=
  empirical (fun u : ↥(residues Q D) => (((u.val : ℝ) / Q : ℝ) : Circle))

private theorem arc_membership (u t r : ℝ) :
    (u : Circle) ∈ closedBall (t : Circle) r ↔
      ∃ z : ℤ, t - r ≤ u + z ∧ u + z ≤ t + r := by
  change u ∈ ((↑) : ℝ → Circle) ⁻¹' closedBall (t : Circle) r ↔ _
  rw [AddCircle.coe_real_preimage_closedBall_eq_iUnion]
  simp only [Set.mem_iUnion, Real.closedBall_eq_Icc, Set.mem_Icc, zsmul_eq_mul, mul_one]
  constructor <;> rintro ⟨z, hl, hu⟩ <;> refine ⟨-z, ?_, ?_⟩ <;> rw [Int.cast_neg] <;>
    linarith

/-- Discrepancy for every closed arc of the coprime grid law. No arc
estimate is assumed. The bound applies to prime powers and arbitrary D dividing Q. -/
theorem residue_arc_error (hQ : 0 < Q) (hd : D ∣ Q) :
    ArcError (residueLaw Q D) (Real.sqrt 30 / Real.sqrt Q) := by
  have hD := Nat.pos_of_dvd_of_pos hd hQ
  have hp : 0 < (residues Q D).card := by
    rw [card_residues hd]
    exact Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hQ hd) hD) (Nat.totient_pos.mpr hD)
  let _ : Nonempty ↥(residues Q D) := by
    obtain ⟨i, hi⟩ := card_pos.mp hp
    exact ⟨⟨i, hi⟩⟩
  let _ : IsProbabilityMeasure (volume : Measure Circle) := unit_probability
  intro c r
  by_cases hr : r < 0
  · rw [closedBall_eq_empty.mpr hr, measureReal_empty, measureReal_empty, sub_zero, abs_zero]
    positivity
  by_cases hr' : 1/2 ≤ r
  · rw [AddCircle.closedBall_eq_univ_of_half_period_le 1 one_ne_zero c (by simpa using hr')]
    unfold residueLaw
    simp only [probReal_univ, sub_self, abs_zero]
    positivity
  let t : ℝ := AddCircle.equivIco 1 0 c
  have ht : (t : Circle) = c := AddCircle.coe_equivIco
  let P (i : ℕ) := ((i / (Q : ℝ) : ℝ) : Circle) ∈ closedBall c r
  have hmem (i : ℕ) : P i ↔ ∃ z : ℤ, t - r ≤ i / (Q : ℝ) + z ∧ i / (Q : ℝ) + z ≤ t + r := by
    unfold P
    rw [← ht, arc_membership]
  have hg := subgrid_count (a := t-r) (b := t+r) hQ P (by linarith) (by linarith)
    (fun i _ z hl hu => (hmem i).mpr ⟨z,hl.le,hu.le⟩) (fun i _ => (hmem i).mp)
  rw [show t+r-(t-r) = 2*r by ring] at hg
  have hc := probability_rate hQ hd (residue_error hQ hd P hg)
  rw [residueLaw, real_empirical _ measurableSet_closedBall, Measure.real_def,
    AddCircle.volume_closedBall, min_eq_right (by linarith : 2*r ≤ 1),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 2*r), Fintype.card_coe, card_residues hd]
  have he : (∑ u : ↥(residues Q D), if P u.val then (1 : ℝ) else 0) =
      (((residues Q D).filter P).card : ℝ) := by
    rw [← Finset.sum_subtype (residues Q D) (fun _ => Iff.rfl)
      (fun i => if P i then (1 : ℝ) else 0), ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  refine le_trans (le_of_eq ?_) hc
  congr 3

end Arithmetic

section CoprimeBlocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]

/-- The remaining arithmetic input. For each single block of signed coordinates,
identify its law with the uniform coprime grid at its product modulus. -/
def CoprimeBlocks (x : ∀ i, Ω i → Circle) (N : ι → ℕ) : Prop :=
  ∀ (a : ι → Bool) (J : Finset ι), Fintype.card ι / 4 < J.card →
    ∃ D : ℕ, D ∣ ∏ i ∈ J, N i ∧
      empirical (partialSum x a J) = residueLaw (∏ i ∈ J, N i) D

/-- Uniform single-arc error for all the blocks needed by the two moment tests. -/
def rate (j : ℕ) := Real.sqrt 30 / Real.sqrt ((2 : ℝ) ^ (j / 4 + 1))

variable {x : ∀ i, Ω i → Circle} {N : ι → ℕ}

omit [∀ i, Nonempty (Ω i)] in
theorem largeBlocks_of_coprime (hN : ∀ i, 2 ≤ N i) (h : CoprimeBlocks x N) :
    LargeBlocks x (rate (Fintype.card ι)) := by
  intro a J hJ
  obtain ⟨D, hd, he⟩ := h a J hJ
  have hprod : 2 ^ (Fintype.card ι / 4 + 1) ≤ ∏ i ∈ J, N i := calc
    _ ≤ (2 : ℕ) ^ J.card := Nat.pow_le_pow_right (by decide) hJ
    _ = ∏ _i ∈ J, (2 : ℕ) := (prod_const _).symm
    _ ≤ _ := prod_le_prod' (fun i _ => hN i)
  have hp : 0 < ∏ i ∈ J, N i := (by positivity : 0 < 2 ^ (Fintype.card ι / 4 + 1)).trans_le hprod
  rw [he]
  intro c r
  refine (residue_arc_error hp hd c r).trans ?_
  unfold rate
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.sqrt_le_sqrt (by exact_mod_cast hprod))

variable [Nonempty ι] {ℓ : ℝ}

/-- Formula (3) in §4 under the finite coprime law. No separate analytic arc
estimate, joint law, independence assumption, or exceptional-pair bound is needed. -/
theorem moments_of_coprime (hN : ∀ i, 2 ≤ N i) (h : CoprimeBlocks x N)
    (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 1) (c : Circle) :
    let X := fun u => (hits x c ℓ u).card / (2 : ℝ) ^ Fintype.card ι
    |(∑ u, X u) / Fintype.card (∀ i, Ω i) - ℓ| ≤ rate (Fintype.card ι) ∧
    |(∑ u, (X u)^2) / Fintype.card (∀ i, Ω i) - ℓ^2| ≤
      4 * rate (Fintype.card ι) + 2 * (8/9 : ℝ) ^ Fintype.card ι :=
  moments_of_arcs hℓ hℓ' (largeBlocks_of_coprime hN h) c

/-- Normalized factorial moments of the actual hit count, under the same
finite law. The estimate includes r larger than the number of hits. -/
theorem distinct_of_coprime (hN : ∀ i, 2 ≤ N i) (h : CoprimeBlocks x N)
    (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 1) (c : Circle) (r : ℕ) :
    let j := Fintype.card ι
    |(∑ u, ((hits x c ℓ u).card.descFactorial r : ℝ) /
      ((2 : ℝ) ^ j) ^ r) / Fintype.card (∀ i, Ω i) - ℓ ^ r| ≤
      (r : ℝ) * ((r : ℝ) - 1) / (2 * 2 ^ j) +
      (r : ℝ) * Real.sqrt (4 * rate j + 2 * (8/9 : ℝ) ^ j + 2 * ℓ * rate j) :=
  distinct_of_arcs hℓ hℓ' (largeBlocks_of_coprime hN h) c r

end CoprimeBlocks

end
end GrossCrossings.Directional.SignFiberSignPairs
