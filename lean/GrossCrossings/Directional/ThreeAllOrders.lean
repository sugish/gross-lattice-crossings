import GrossCrossings.Directional.ThreeOrderRange
import GrossCrossings.Directional.ThreeRareOrders
import GrossCrossings.Directional.ThreeSelectedLimit

/-!
# A single error bound for the selected and independent samples

The low-order second moments are computed at the observation interval's
endpoint, which need not be the observation point. The raw discrepancy and
the three rare-curve discrepancies are evaluated on the same pair of samples.
The vanishing coefficient below is independent of the order.
-/

namespace GrossCrossings.Directional.ThreeAllOrders

open Real Filter Topology Asymptotics ThreePrefix ThreeOrderRange ThreeSandwich ThreeRareOrders

noncomputable section

variable {α : Type*} {l : Filter α} {m R K : α → ℕ}

/-- Equation (2), with the choice of order after the eventual threshold. -/
def Simultaneous (l : Filter α) (m : α → ℕ) (F H : α → ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ ε : α → ℝ, Tendsto ε l (𝓝 0) ∧
    ∀ᶠ i in l, 0 ≤ ε i ∧ ∀ r : ℕ, 1 ≤ r → r ≤ count (m i) →
      |F i r - H i r| ≤ exp (-c * m i) +
        ε i * (((count (m i)).descFactorial r : ℝ) * mass (m i))

/-- A varying order may cross the pivot arbitrarily often. -/
theorem Simultaneous.mixed {F H : α → ℕ → ℝ} {r : α → ℕ}
    (h : Simultaneous l m F H) (hr : ∀ᶠ i in l, 1 ≤ r i ∧ r i ≤ count (m i)) :
    ThreeSelectedLimit.Mixed l (fun i => (m i : ℝ))
      (fun i => ((count (m i)).descFactorial (r i) : ℝ) * mass (m i))
      (fun i => F i (r i)) (fun i => H i (r i)) := by
  obtain ⟨c, hc, ε, hε, h⟩ := h
  refine ⟨c, hc, 1, zero_le_one, ε, hε, ?_⟩
  filter_upwards [h, hr] with i hi hri
  rw [one_mul]
  exact ⟨hi.1, hi.2 _ hri.1 hri.2⟩

/-- Take the maximum only over high orders. Zero padding handles even
an empty high range without changing the limiting assertion. -/
private theorem envelope {M : α → ℕ} {D B : α → ℕ → ℝ}
    (hB : ∀ i, ∀ r ≤ M i, 0 < B i r)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∀ r : ℕ, R i ≤ r → r ≤ M i →
      |D i r| ≤ δ * B i r) :
    ∃ ε : α → ℝ, Tendsto ε l (𝓝 0) ∧ ∀ i, 0 ≤ ε i ∧
      ∀ r : ℕ, R i ≤ r → r ≤ M i → |D i r| ≤ ε i * B i r := by
  let f := fun (i : α) (r : ℕ) => if R i ≤ r then |D i r| / B i r else 0
  let ε := fun i => (Finset.range (M i + 1)).sup' Finset.nonempty_range_add_one (f i)
  have hε : ∀ i, 0 ≤ ε i := by
    intro i
    refine le_trans ?_ (Finset.le_sup' (f i) (Finset.mem_range_succ_iff.mpr (Nat.zero_le (M i))))
    unfold f
    split
    · exact div_nonneg (abs_nonneg _) (hB i 0 (Nat.zero_le _)).le
    · exact le_rfl
  refine ⟨ε, tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (hε i),
    ?_⟩, ?_⟩
  · intro a ha
    filter_upwards [h (a/2) (half_pos ha)] with i hi
    refine lt_of_le_of_lt (Finset.sup'_le _ _ ?_) (half_lt_self ha)
    intro r hr
    have hr' := Finset.mem_range_succ_iff.mp hr
    unfold f
    split
    · exact (div_le_iff₀ (hB i r hr')).mpr (hi r ‹_› hr')
    · exact (half_pos ha).le
  · intro i
    refine ⟨hε i, fun r hR hr => ?_⟩
    rw [← div_le_iff₀ (hB i r hr)]
    have hsup : f i r ≤ ε i := Finset.le_sup' (f i) (Finset.mem_range_succ_iff.mpr hr)
    simpa only [f, if_pos hR] using hsup

/-- Selection discrepancy (2). The reference weights V are used at
both the observation point X and the endpoint Xj. The prime estimate,
endpoint moments, selection budgets and independent width are inputs. -/
theorem uniform
    {I J : α → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    {W : ∀ i, I i → ℝ} {Y : ∀ i, I i → ℕ}
    {V : ∀ i, J i → ℝ} {X Xj : ∀ i, J i → ℕ}
    {P S₀ S₁ S₂ : α → ℝ} {C x C₀ C₁ C₂ : ℝ}
    (hpnt : PrimeLog) (hm : Tendsto m l atTop)
    (hR : ∀ᶠ i in l, ThreePivot.pivot (m i) (R i))
    (hp : ∀ᶠ i in l, 0 < P i)
    (hpa : Tendsto (fun i => P i * mass (m i)) l atTop)
    (hmK : ∀ᶠ i in l, m i ≤ K i) (hK : ∀ᶠ i in l, 1 ≤ P i * mass (K i))
    (hw : ∀ᶠ i in l, ∀ j, 0 ≤ W i j) (hy : ∀ᶠ i in l, ∀ j, Y i j ≤ count (m i))
    (hv : ∀ᶠ i in l, ∀ j, 0 ≤ V i j) (hx : ∀ᶠ i in l, ∀ j, X i j ≤ count (m i))
    (hv₁ : ∀ᶠ i in l, ∑ j, V i j = 1) (hxj : ∀ᶠ i in l, ∀ j, Xj i j ≤ count (m i))
    (hC : 0 ≤ C) (hx₀ : 0 ≤ x)
    (hE : ∀ᶠ i in l, ThreeLowOrders.first (V i) (Xj i) (R i - 1) ≤ x ^ (R i - 1) + 1)
    (h6 : ∀ᶠ i in l, ∀ k, 1 ≤ k → k < R i →
      |moment (W i) (Y i) k - moment (V i) (X i) k| ≤
        C * (((K i - m i : ℕ) : ℝ) + 1) * k * √(ThreeLowOrders.second (V i) (Xj i) k / P i))
    (hwidth : (fun i => mean (count (m i)) (V i) (X i) (R i + 1) -
      perfectMass (count (m i)) (V i) (X i)) =o[l] (fun i => mass (m i)))
    (hpivot : Budget l P (fun i => mass (m i)) (fun i => ((K i - m i : ℕ) : ℝ) + 1)
      S₀ (fun i => mean (count (m i)) (W i) (Y i) (R i) -
        mean (count (m i)) (V i) (X i) (R i)) C₀)
    (hupper : Budget l P (fun i => mass (m i)) (fun i => ((K i - m i : ℕ) : ℝ) + 1)
      S₁ (fun i => mean (count (m i)) (W i) (Y i) (R i + 1) -
        mean (count (m i)) (V i) (X i) (R i + 1)) C₁)
    (hlower : Budget l P (fun i => mass (m i)) (fun i => ((K i - m i : ℕ) : ℝ) + 1)
      S₂ (fun i => perfectMass (count (m i)) (W i) (Y i) -
        perfectMass (count (m i)) (V i) (X i)) C₂) :
    Simultaneous l m (fun i => moment (W i) (Y i)) (fun i => moment (V i) (X i)) := by
  have h7 : ∀ᶠ i in l, (((K i - m i : ℕ) : ℝ) + 1) ^ 4 ≤ 2 * P i * mass (m i) := by
    filter_upwards [hp, hK, hmK] with i hi hiK him
    exact prefix_cost hi (ThreeBudget.step oddPrime_ge) hiK him
  let D := fun i k => moment (W i) (Y i) k - moment (V i) (X i) k
  let B := fun i r => ((count (m i)).descFactorial r : ℝ) * mass (m i)
  have ha : ∀ i, 0 < mass (m i) := fun i => ThreeBudget.a_pos oddPrime_ge _
  have hB : ∀ i, ∀ r ≤ count (m i), 0 < B i r := fun i _ hr =>
    mul_pos (ThreeScoreSquare.denominator_pos hr) (ha i)
  have hh : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∀ r : ℕ, R i ≤ r → r ≤ count (m i) →
      |D i r| ≤ δ * B i r := by
    intro δ hδ
    filter_upwards [uniform_rare (M := fun i => count (m i)) hp hpa h7 hw hy hv hx
      hwidth hpivot hupper hlower hδ] with i hi r hr hr'
    simpa only [D, B, abs_of_pos (ha i), mul_assoc] using hi r hr hr'
  obtain ⟨ε, hε, he⟩ := envelope hB hh
  have hc := log_pos (by norm_num : (1 : ℝ) < 4/3)
  let c := log (4/3) / 4
  have hc' : c < log (4/3) / 2 := by unfold c; linarith
  refine ⟨c, by unfold c; positivity, ε, hε, ?_⟩
  filter_upwards [hm.eventually (low hpnt C x c hC hx₀ hc'), hR, hmK, hp, hK, hv, hv₁,
    hxj, hE, h6] with i hi hRi himK hip hiK hiv hiv₁ hixj hiE hi6
  refine ⟨(he i).1, fun r hr hrM => ?_⟩
  rcases lt_or_ge r (R i) with hrR | hrR
  · have hlo := hi (V i) (Xj i) (D i) hRi himK hip hiK hiv hiv₁ hixj hiE hi6 r hr hrR
    exact hlo.trans (le_add_of_nonneg_right (mul_nonneg (he i).1 (hB i r hrM).le))
  · exact ((he i).2 r hrR hrM).trans (le_add_of_nonneg_left (exp_pos _).le)

end

end GrossCrossings.Directional.ThreeAllOrders
