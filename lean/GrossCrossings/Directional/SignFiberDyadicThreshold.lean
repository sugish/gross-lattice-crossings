import GrossCrossings.Directional.SignFiberDiskEvent

/-!
# Horizontal thresholds for a single external sign row

The internal signs are counted without factorial weighting. At threshold
one the lower test uses the exact covering of the circle. The error in
the conditional probability is charged only on the vertical test.
-/

namespace GrossCrossings.Directional.SignFiberDyadicThreshold

open Finset Real SignFiberGrid SignFiberSignPairs SignFiberHaarPair
  SignFiberHorizontalLink SignFiberHorizontalExp SignFiberVerticalPattern
  SignFiberDiskEvent SignFiberVerticalPartial SignFiberClipped

noncomputable section

/-- Indicator with the boundary included. -/
def gate (t x : ℝ) : ℝ := if t ≤ x then 1 else 0

/-- The positive threshold in the clipped horizontal section can also
be tested directly in the closed disk. -/
theorem gate_sphere {t z : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hz : 0 < z) (v : ℝ) :
    gate t (min 1 (width v / z)) =
      if (t * z / 2) ^ 2 + v ^ 2 ≤ 1 then 1 else 0 := by
  have h : t ≤ min 1 (width v / z) ↔ (t * z / 2) ^ 2 + v ^ 2 ≤ 1 := by
    rw [le_min_iff, and_iff_right ht', le_div_iff₀ hz, width, mul_comm (2 : ℝ),
      ← div_le_iff₀ (by norm_num : (0 : ℝ) < 2), Real.le_sqrt' (by positivity)]
    exact le_sub_iff_add_le
  simp only [gate, h]

/-- The lower threshold clips at one, where the empirical fraction
is exactly one. The upper threshold does not require any clipping. -/
theorem point_sandwich {x ℓ τ η : ℝ} (hτ : τ ≤ 1) (hη : 0 < η)
    (hcover : 1 ≤ ℓ → x = 1) :
    gate (min 1 (τ + η)) ℓ - |x - ℓ| / η ≤ gate τ x ∧
      gate τ x ≤ gate (τ - η) ℓ + |x - ℓ| / η := by
  have hpos : 0 ≤ |x - ℓ| / η := by positivity
  unfold gate
  constructor
  · by_cases hl : min 1 (τ + η) ≤ ℓ
    · rw [if_pos hl]
      by_cases hx : τ ≤ x
      · rw [if_pos hx]
        linarith
      · rw [if_neg hx]
        have hu : τ + η ≤ ℓ := (min_le_iff.mp hl).resolve_left
          (fun he => hx (by rw [hcover he]; exact hτ))
        have hp : 1 ≤ |x - ℓ| / η :=
          (le_div_iff₀ hη).mpr (by linarith [neg_le_abs (x - ℓ)])
        linarith
    · rw [if_neg hl]
      split <;> linarith
  · by_cases hl : τ - η ≤ ℓ
    · rw [if_pos hl]
      split <;> linarith
    · rw [if_neg hl]
      by_cases hx : τ ≤ x
      · rw [if_pos hx, zero_add, le_div_iff₀ hη]
        linarith [le_abs_self (x - ℓ)]
      · rw [if_neg hx]
        linarith

/-- Turn a mean absolute error into a probability bound, even when
there is an atom at the requested threshold. -/
theorem mean_sandwich {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) {ℓ τ η ε : ℝ} (hτ : τ ≤ 1) (hη : 0 < η)
    (hcover : ∀ i, 1 ≤ ℓ → X i = 1)
    (he : (∑ i, |X i - ℓ|) / Fintype.card Ω ≤ ε) :
    gate (min 1 (τ + η)) ℓ - ε / η ≤ (∑ i, gate τ (X i)) / Fintype.card Ω ∧
    (∑ i, gate τ (X i)) / Fintype.card Ω ≤ gate (τ - η) ℓ + ε / η := by
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hs (i : Ω) := point_sandwich hτ hη (hcover i)
  have h₁ := div_le_div_of_nonneg_right
    (sum_le_sum (s := univ) fun i _ => (hs i).1) hn.le
  have h₂ := div_le_div_of_nonneg_right
    (sum_le_sum (s := univ) fun i _ => (hs i).2) hn.le
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← sum_div, sub_div, add_div, mul_div_cancel_left₀ _ hn.ne'] at h₁ h₂
  have h := div_le_div_of_nonneg_right he hη.le
  rw [div_right_comm] at h
  exact ⟨(sub_le_sub_left h _).trans h₁, h₂.trans (add_le_add le_rfl h)⟩

section Arc

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The observed proportion of the internal signs that pass. -/
def arcFraction (L : κ → ℕ) (y : ∀ i, Point (L i)) (c : Circle) (ℓ : ℝ)
    (u : ∀ i, Row (y i)) : ℝ :=
  (hits (abscissa L y) c ℓ u).card / (2 : ℝ) ^ Fintype.card κ

/-- A closed arc of length one includes even the antipodal point. -/
theorem arcFraction_one (L : κ → ℕ) (y : ∀ i, Point (L i)) (c : Circle)
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (u : ∀ i, Row (y i)) :
    arcFraction L y c ℓ u = 1 := by
  have hB : Metric.closedBall c (ℓ / 2) = Set.univ :=
    AddCircle.closedBall_eq_univ_of_half_period_le 1 one_ne_zero c
      (by simpa using (div_le_div_of_nonneg_right hℓ (by norm_num : (0:ℝ) ≤ 2)))
  have hh : hits (abscissa L y) c ℓ u = univ := by
    ext τ
    simp only [hits, SignFiberHorizontal.passing, mem_filter, hB, Set.mem_univ,
      mem_univ, and_self]
  rw [arcFraction, hh, card_univ, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat, div_self (by positivity)]

def rowTail (L : κ → ℕ) (y : ∀ i, Point (L i)) (c : Circle) (ℓ τ : ℝ) : ℝ :=
  (∑ u, gate τ (arcFraction L y c ℓ u)) / Fintype.card (∀ i, Row (y i))

variable [Nonempty κ]

/-- Uniform in the horizontal center and in every prescribed vertical row.
The envelope is at most exp(-δm/128) for j ≥ δm and m sufficiently large. -/
theorem arc_L1 (L : κ → ℕ) (hc : Pairwise (fun i j => (L i).Coprime (L j)))
    (y : ∀ i, Point (L i)) (h₂ : ∀ i, 2 ≤ L i) (c : Circle)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 1) :
    (∑ u, |arcFraction L y c ℓ u - ℓ|) / Fintype.card (∀ i, Row (y i)) ≤
      envelope 1 (Fintype.card κ) := by
  let X := arcFraction L y c ℓ
  let j := Fintype.card κ
  let D := Fintype.card (∀ i, Row (y i))
  have hD : (0 : ℝ) < D := by exact_mod_cast Fintype.card_pos
  have hs : ∑ _ : (∀ i, Row (y i)), (D : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hD.ne'
  have h₁ : ℓ - rate j ≤ ∑ u, (D : ℝ)⁻¹ * X u := by
    simp only [inv_mul_eq_div, ← sum_div]
    exact sub_le_comm.mp (by
      have h := (abs_le.mp (row_moments L hc y h₂ hℓ hℓ' c).1).1
      change -rate j ≤ (∑ u, X u) / D - ℓ at h
      linarith)
  have h₂' : ∑ u, (D : ℝ)⁻¹ * X u ^ 2 ≤
      ℓ ^ 2 + (4 * rate j + 2 * (8/9 : ℝ) ^ j) := by
    simp only [inv_mul_eq_div, ← sum_div]
    have h := (abs_le.mp (row_moments L hc y h₂ hℓ hℓ' c).2).2
    change (∑ u, X u ^ 2) / D - ℓ ^ 2 ≤ 4 * rate j + 2 * (8/9 : ℝ) ^ j at h
    linarith
  have h := SignFiberCollision.mean_absolute univ (fun _ => (D : ℝ)⁻¹) X
    (fun _ _ => by positivity) hs hℓ h₁ h₂'
  simp only [inv_mul_eq_div, ← sum_div] at h
  refine h.trans ?_
  simpa only [Nat.cast_one, sub_self, mul_zero, zero_div, one_mul, zero_add] using
    cost_le (show (1 : ℕ) ≤ 1 from le_rfl) hℓ' j

theorem row_sandwich (L : κ → ℕ) (hc : Pairwise (fun i j => (L i).Coprime (L j)))
    (y : ∀ i, Point (L i)) (h₂ : ∀ i, 2 ≤ L i) (c : Circle)
    {ℓ τ η : ℝ} (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 1) (hτ : τ ≤ 1) (hη : 0 < η) :
    gate (min 1 (τ + η)) ℓ - envelope 1 (Fintype.card κ) / η ≤ rowTail L y c ℓ τ ∧
      rowTail L y c ℓ τ ≤ gate (τ - η) ℓ + envelope 1 (Fintype.card κ) / η :=
  mean_sandwich _ hτ hη (fun u h => arcFraction_one L y c h u)
    (arc_L1 L hc y h₂ c hℓ hℓ')

end Arc

/-- The same exponential rate applies with the fixed envelope parameter one. -/
theorem threshold_exp {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ j : ℕ, δ * m ≤ (j : ℝ) →
      ∀ η : ℝ, 0 < η → envelope 1 j / η ≤ exp (-δ/128*m) / η := by
  filter_upwards [envelope_exp hδ, Filter.eventually_ge_atTop 1] with m hm hm'
  intro j hj η hη
  apply div_le_div_of_nonneg_right _ hη.le
  refine le_trans ?_ (hm j hj)
  unfold envelope
  have h : ((1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm'
  gcongr

section Disk

open SignFiberVerticalSection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (N : ι → ℕ) (J : Finset ι) (σ : ↥Jᶜ → Bool)
  (y : Inside (orders N J)) (x : ↥(outside (orders N Jᶜ)))

/-- Vertical distance of the external row from the central section. -/
def height (t₂ : ℝ) : ℝ :=
  ‖total (orders N Jᶜ) σ (shift (orders N J) t₂ (key (orders N J) y)) x.val‖

/-- Counts observed after refreshing only the internal abscissas. -/
def count (s β u t₁ t₂ : ℝ) (w : Rows (orders N J) y) : ℕ :=
  (diskHits N J σ ((eventEquiv N J) (resample (orders N J) y w, x)).val s β u t₁ t₂).card

/-- The real fraction agrees with the arithmetic count, pointwise in all
the external inputs, the shear and the shift. -/
theorem count_fraction {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (hsep : u * s < 1 / 2)
    (β t₁ t₂ : ℝ) (w : Rows (orders N J) y) :
    (count N J σ y x s β u t₁ t₂ w : ℝ) / (2 : ℝ) ^ J.card =
      if height N J σ y x t₂ ≤ u * s then
        arcFraction (orders N J) (points (orders N J) y)
          (arcCenter (orders N Jᶜ) σ (orders N J) β t₁ t₂ (key (orders N J) y) x.val)
          (min 1 (width (height N J σ y x t₂ / (u * s)) / (s / u))) w
      else 0 := by
  have he := value_eq_diskHits N J σ ((eventEquiv N J) (resample (orders N J) y w, x))
    hs hu hsep β t₁ t₂ (show 0 < 1 by decide)
  dsimp only at he
  rw [Equiv.symm_apply_apply, value, key_resample] at he
  simp only [observed, Nat.descFactorial_one, pow_one] at he
  exact he.symm

/-- Probability for the original integer threshold in a single external
sign row, conditional on all ordinates and on the external abscissas. -/
def diskTail (s β u t₁ t₂ : ℝ) (n : ℕ) : ℝ :=
  (∑ w : Rows (orders N J) y, if n ≤ count N J σ y x s β u t₁ t₂ w then (1:ℝ) else 0) /
    Fintype.card (Rows (orders N J) y)

theorem diskTail_eq {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (hsep : u * s < 1 / 2)
    (β t₁ t₂ : ℝ) {n : ℕ} (hn : 0 < n) :
    diskTail N J σ y x s β u t₁ t₂ n =
      if height N J σ y x t₂ ≤ u * s then
        rowTail (orders N J) (points (orders N J) y)
          (arcCenter (orders N Jᶜ) σ (orders N J) β t₁ t₂ (key (orders N J) y) x.val)
          (min 1 (width (height N J σ y x t₂ / (u * s)) / (s / u)))
          ((n : ℝ) / 2 ^ J.card)
      else 0 := by
  have h (d : ℕ) :
      (if n ≤ d then (1 : ℝ) else 0) =
        gate ((n : ℝ) / 2 ^ J.card) (d / (2 : ℝ) ^ J.card) := by
    simp only [gate, div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ J.card),
      Nat.cast_le]
  have hτ : 0 < (n : ℝ) / 2 ^ J.card := by positivity
  unfold diskTail
  by_cases hv : height N J σ y x t₂ ≤ u * s
  · rw [if_pos hv, rowTail]
    refine congrArg (fun a : ℝ => a / Fintype.card (Rows (orders N J) y))
      (sum_congr rfl fun w _ => ?_)
    rw [h, count_fraction N J σ y x hs hu hsep, if_pos hv]
  · rw [if_neg hv, sum_eq_zero, zero_div]
    intro w _
    rw [h, count_fraction N J σ y x hs hu hsep, if_neg hv, gate, if_neg hτ.not_ge]

/-- The complete coverage case, including the endpoint n = 2^j. -/
theorem diskTail_full {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (hsep : u * s < 1 / 2)
    (β t₁ t₂ : ℝ) (hv : height N J σ y x t₂ ≤ u * s)
    (hfull : s / u ≤ width (height N J σ y x t₂ / (u * s))) :
    diskTail N J σ y x s β u t₁ t₂ (2 ^ J.card) = 1 := by
  rw [diskTail_eq N J σ y x hs hu hsep β t₁ t₂ (by positivity), if_pos hv, rowTail]
  have hℓ : 1 ≤ min 1 (width (height N J σ y x t₂ / (u * s)) / (s / u)) :=
    le_min le_rfl ((one_le_div (by positivity : 0 < s / u)).mpr hfull)
  have hp : 0 < (Fintype.card (Rows (orders N J) y) : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  simp only [arcFraction_one _ _ _ hℓ, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity :
    (2 : ℝ) ^ J.card ≠ 0), gate, le_refl, if_true, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact div_self hp.ne'

/-- A localized error. A failed vertical test has no loss. -/
theorem disk_sandwich (hc : Pairwise (fun i j => (N i).Coprime (N j)))
    (h₂ : ∀ i, 2 ≤ N i) {s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (hsep : u * s < 1 / 2) (β t₁ t₂ : ℝ)
    {n : ℕ} (hn : 0 < n) (hn' : n ≤ 2 ^ J.card) (hJ : J.Nonempty)
    {η : ℝ} (hη : 0 < η) :
    let τ := (n : ℝ) / 2 ^ J.card
    let v := height N J σ y x t₂
    let ℓ := min 1 (width (v / (u * s)) / (s / u))
    let ε := envelope 1 J.card / η
    (if v ≤ u * s then gate (min 1 (τ + η)) ℓ - ε else 0) ≤
      diskTail N J σ y x s β u t₁ t₂ n ∧
    diskTail N J σ y x s β u t₁ t₂ n ≤
      (if v ≤ u * s then gate (τ - η) ℓ + ε else 0) := by
  let _ : Nonempty ↥J := hJ.to_subtype
  dsimp only
  rw [diskTail_eq N J σ y x hs hu hsep β t₁ t₂ hn]
  by_cases hv : height N J σ y x t₂ ≤ u * s
  · simp only [if_pos hv]
    have hτ : (n : ℝ) / 2 ^ J.card ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast hn')
    have hℓ : 0 ≤ min 1 (width (height N J σ y x t₂ / (u * s)) / (s / u)) :=
      le_min zero_le_one (by unfold width; positivity)
    simpa only [Fintype.card_coe] using
      row_sandwich (orders N J) (hc.comp_of_injective Subtype.val_injective)
        (points (orders N J) y) (fun i => h₂ i.val)
        (arcCenter (orders N Jᶜ) σ (orders N J) β t₁ t₂ (key (orders N J) y) x.val)
        hℓ (min_le_left _ _) hτ hη
  · simp [hv]

end Disk

end
end GrossCrossings.Directional.SignFiberDyadicThreshold
