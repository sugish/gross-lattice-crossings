import GrossCrossings.Directional.SignFiberVerticalPattern
import GrossCrossings.Directional.SignFiberMetric
import GrossCrossings.Directional.SignFiberRepresentatives

/-!
# From a signed section to actual closed disk hits

Below half the vertical spacing, each internal sign row has the same
centered vertical coordinate. Its sign still matters for the shear.
The horizontal center therefore uses that real coordinate, while the
width uses only its absolute value. The resulting predicate agrees
pointwise with existence of an integral lattice translate in the disk.
This proves (4) in §4 of `poisson-fiber-law.md` for a fixed external row.
-/

namespace GrossCrossings.Directional.SignFiberDiskEvent

open Finset Real SignQuadruples SignFiberGrid SignFiberIndependence SignFiberMetric
open SignFiberHaarPair SignFiberVerticalPartial SignFiberVerticalPattern
open SignFiberRepresentatives
open SignFiberArc SignFiberClipped SignFiberSignPairs SignFiberHorizontalLink

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Basis coordinates of the primitive residue pair, before passing to the circle. -/
def a {n : ℕ} (x : Point n) : ℝ := x.val.1 / (n : ℝ)
def b {n : ℕ} (x : Point n) : ℝ := x.val.2 / (n : ℝ)

/-- Use the same integer signs as the vertical and horizontal sums. -/
def signed (σ : ι → Bool) (f : ι → ℝ) : ℝ := ∑ i, sign (σ i) • f i

omit [DecidableEq ι] in
theorem signed_ite (σ : ι → Bool) (f : ι → ℝ) :
    signed σ f = ∑ i, if σ i then f i else -f i := by
  refine sum_congr rfl fun i _ => ?_
  cases he : σ i <;> simp [sign]

/-- The original closed-disk test in real basis coordinates, with any
common shift and any full sign row. -/
def signedHit (N : ι → ℕ) (x : ∀ i, Point (N i)) (s β u t₁ t₂ : ℝ) (σ : ι → Bool) : Prop :=
  Hit s β (t₁ + signed σ (fun i => a (x i))) (t₂ + signed σ (fun i => b (x i))) u

/-- Keep the sign of the centered vertical coordinate for the shear. -/
def centered (v : ℝ) : ℝ := v - round v

theorem centered_eq {v w : ℝ} (he : (v : Circle) = (w : Circle)) :
    centered v = centered w := by
  have h : ((v - w : ℝ) : Circle) = 0 := by rw [AddCircle.coe_sub, he, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).mp h
  rw [zsmul_eq_mul, mul_one] at hk
  rw [show v = w + (k : ℝ) by linarith, centered, centered, round_add_intCast, Int.cast_add]
  ring

private theorem norm_centered (v : ℝ) : ‖(v : Circle)‖ = |centered v| := by
  simp only [AddCircle.norm_eq, inv_one, one_mul, mul_one, centered]

omit [DecidableEq ι] in
private theorem coe_sum (f : ι → ℝ) :
    ((∑ i, f i : ℝ) : Circle) = ∑ i, (f i : Circle) :=
  map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) f univ

omit [DecidableEq ι] in
theorem coe_signed (σ : ι → Bool) (f : ι → ℝ) :
    (signed σ f : Circle) = ∑ i, sign (σ i) • (f i : Circle) := by
  simp only [signed, coe_sum, AddCircle.coe_zsmul]

omit [Fintype ι] [DecidableEq ι] in
private theorem coe_point (N : ι → ℕ) (y : Inside N) (i : ι) (d : Bool) :
    sign d • (b (points N y i) : Circle) = (b (points N y i) : Circle) := by
  have hy := (y i).property
  simp only [freeSigns, mem_filter, mem_univ, true_and] at hy
  have hneg : -(b (points N y i) : Circle) = (b (points N y i) : Circle) :=
    neg_eq_iff_add_eq_zero.mpr (by rw [← two_nsmul]; exact hy)
  cases d <;> simp [sign, hneg]

omit [DecidableEq ι] in
/-- Every internal vertical sign can be replaced by +1 in the circle. -/
theorem free_signed (L : ι → ℕ) (y : Inside L) (τ : ι → Bool) :
    (signed τ (fun i => b (points L y i)) : Circle) =
      ((∑ i, key L y i / (L i : ℝ) : ℝ) : Circle) := by
  rw [coe_signed, coe_sum]
  exact sum_congr rfl fun i _ => coe_point L y i (τ i)

/-- The vertical shift consists of the common shift and the internal
ordinates, which are sign-independent modulo integers. -/
def shift (L : κ → ℕ) (t₂ : ℝ) (k : κ → ℕ) : Circle :=
  ((t₂ + ∑ i, k i / (L i : ℝ) : ℝ) : Circle)

/-- An unsigned internal lift including the signed external contributions. -/
def lift (N : ι → ℕ) (σ : ι → Bool) (L : κ → ℕ) (t₂ : ℝ)
    (k : κ → ℕ) (x : ∀ i, Point (N i)) : ℝ :=
  t₂ + (∑ i, k i / (L i : ℝ)) + signed σ (fun i => b (x i))

/-- The center cancels the entire horizontal translation, including the
shear of the signed centered ordinate. -/
def arcCenter (N : ι → ℕ) (σ : ι → Bool) (L : κ → ℕ) (β t₁ t₂ : ℝ)
    (k : κ → ℕ) (x : ∀ i, Point (N i)) : Circle :=
  -((t₁ + signed σ (fun i => a (x i)) + β * centered (lift N σ L t₂ k x) : ℝ) : Circle)

omit [DecidableEq ι] [DecidableEq κ] in
theorem coe_lift (N : ι → ℕ) (σ : ι → Bool) (L : κ → ℕ) (t₂ : ℝ)
    (k : κ → ℕ) (x : ∀ i, Point (N i)) :
    (lift N σ L t₂ k x : Circle) = total N σ (shift L t₂ k) x := by
  rw [lift, AddCircle.coe_add, coe_signed]
  rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem lift_eq (N : ι → ℕ) (σ : ι → Bool) (L : κ → ℕ) (t₂ : ℝ)
    (y : Inside L) (x : ∀ i, Point (N i)) (τ : κ → Bool) :
    ((t₂ + signed τ (fun j => b (points L y j)) + signed σ (fun i => b (x i)) : ℝ) : Circle) =
      (lift N σ L t₂ (key L y) x : Circle) := by
  simp only [lift, AddCircle.coe_add, free_signed L y τ]

/-- After centering the second coordinate in the real line, the first
coordinate is tested on a translated closed arc. The vertical lift may
be changed by any integer. -/
theorem hit_iff_arc {s β u A B D H : ℝ} (hs : 0 < s) (hu : 0 < u)
    (hsep : u * s < 1 / 2) (he : (B : Circle) = (D : Circle)) :
    Hit s β (A + H) B u ↔ ‖(D : Circle)‖ ≤ u * s ∧
      (H : Circle) ∈ Metric.closedBall (-((A + β * centered D : ℝ) : Circle))
        (min 1 (width (‖(D : Circle)‖ / (u * s)) / (s / u)) / 2) := by
  rw [hit_centered hs hu hsep]
  change |centered B| ≤ u * s ∧ 2 * nearest (A + H + β * centered B) ≤
    min 1 (2 * √(1 - (centered B / (u * s)) ^ 2) / (s / u)) ↔ _
  rw [centered_eq he, norm_centered, Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add,
    ← AddCircle.coe_add, norm_centered, le_div_iff₀ (by norm_num : (0:ℝ) < 2),
    mul_comm _ (2:ℝ), show H + (A + β * centered D) = A + H + β * centered D by ring]
  simp only [nearest, width, div_pow, sq_abs]
  rfl

/-- The unrefreshed row used in the arithmetic hit count. -/
def original (L : κ → ℕ) (y : Inside L) : Rows L y := fun i => ⟨points L y i, rfl⟩

theorem arc_hit (L : κ → ℕ) (y : Inside L) (c : Circle) (ℓ : ℝ) (τ : κ → Bool) :
    τ ∈ hits (abscissa L (points L y)) c ℓ (original L y) ↔
      (signed τ (fun j => a (points L y j)) : Circle) ∈ Metric.closedBall c (ℓ / 2) := by
  rw [coe_signed]
  simp only [hits, SignFiberHorizontal.passing, mem_filter, mem_univ, true_and]
  rfl

/-- Split a full real basis sum into the internal and external blocks. -/
theorem signed_combine (J : Finset ι) (σ : ↥Jᶜ → Bool) (τ : ↥J → Bool) (f : ι → ℝ) :
    signed (combine J σ τ) f =
      signed τ (fun i => f i.val) + signed σ (fun i => f i.val) := by
  unfold signed
  rw [← sum_add_sum_compl J, ← sum_coe_sort J, ← sum_coe_sort Jᶜ]
  simp only [combine_internal, combine_external]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem active_iff (N : ι → ℕ) (σ : ι → Bool) (L : κ → ℕ)
    (y : Inside L) (x : ∀ i, Point (N i)) (τ : κ → Bool)
    {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (hsep : u * s < 1 / 2) (β t₁ t₂ : ℝ) :
    Hit s β (t₁ + (signed τ (fun j => a (points L y j)) + signed σ (fun i => a (x i))))
      (t₂ + (signed τ (fun j => b (points L y j)) + signed σ (fun i => b (x i)))) u ↔
    ‖total N σ (shift L t₂ (key L y)) x‖ ≤ u * s ∧
      (signed τ (fun j => a (points L y j)) : Circle) ∈
        Metric.closedBall (arcCenter N σ L β t₁ t₂ (key L y) x)
          (min 1 (width (‖total N σ (shift L t₂ (key L y)) x‖ / (u * s)) / (s / u)) / 2) := by
  rw [add_comm (signed τ (fun j => a (points L y j))), ← add_assoc t₁, ← add_assoc t₂,
    hit_iff_arc hs hu hsep (lift_eq N σ L t₂ y x τ), coe_lift]
  rfl

/-- Actual labels hitting the disk for a fixed external row. The integer
translates in `Hit` range over the entire lattice. -/
def diskHits (N : ι → ℕ) (J : Finset ι) (σ : ↥Jᶜ → Bool)
    (x : ∀ i, Point (N i)) (s β u t₁ t₂ : ℝ) : Finset (↥J → Bool) := by
  classical
  exact univ.filter (fun τ => signedHit N x s β u t₁ t₂ (combine J σ τ))

theorem mem_diskHits (N : ι → ℕ) (J : Finset ι) (σ : ↥Jᶜ → Bool)
    (x : ∀ i, Point (N i)) (s β u t₁ t₂ : ℝ) (τ : ↥J → Bool) :
    τ ∈ diskHits N J σ x s β u t₁ t₂ ↔ signedHit N x s β u t₁ t₂ (combine J σ τ) := by
  simp [diskHits]

omit [DecidableEq ι] in
private theorem fraction_eq (N : ι → ℕ) (σ : ι → Bool) (L : κ → ℕ)
    (y : Inside L) (x : ∀ i, Point (N i))
    {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (hsep : u * s < 1 / 2)
    (β t₁ t₂ : ℝ) {r : ℕ} (hr : 0 < r) (D : Finset (κ → Bool))
    (hD : ∀ τ, τ ∈ D ↔
      Hit s β (t₁ + (signed τ (fun j => a (points L y j)) + signed σ (fun i => a (x i))))
        (t₂ + (signed τ (fun j => b (points L y j)) + signed σ (fun i => b (x i)))) u) :
    value N σ (shift L t₂) L (arcCenter N σ L β t₁ t₂) (u * s) (s / u) r y x =
      (D.card.descFactorial r : ℝ) / ((2 : ℝ) ^ Fintype.card κ) ^ r := by
  have hτ (τ) := (hD τ).trans (active_iff N σ L y x τ hs hu hsep β t₁ t₂)
  unfold value
  by_cases h : ‖total N σ (shift L t₂ (key L y)) x‖ ≤ u * s
  · have he : D = hits (abscissa L (points L y)) (arcCenter N σ L β t₁ t₂ (key L y) x)
        (min 1 (width (‖total N σ (shift L t₂ (key L y)) x‖ / (u * s)) / (s / u)))
        (original L y) := by
      ext τ
      rw [hτ, and_iff_right h, arc_hit]
    rw [if_pos h, he]
    rfl
  · have he : D = ∅ := eq_empty_iff_forall_notMem.mpr fun τ hmem => h ((hτ τ).mp hmem).1
    rw [if_neg h, he, card_empty, Nat.descFactorial_eq_zero_iff_lt.mpr hr, Nat.cast_zero, zero_div]

/-- Exact identification with the ordered distinct disk-hit count on an
actual full input. The integer signs on all coordinates are retained. -/
theorem value_eq_diskHits (N : ι → ℕ) (J : Finset ι) (σ : ↥Jᶜ → Bool)
    (q : ↥(event N J)) {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (hsep : u * s < 1 / 2)
    (β t₁ t₂ : ℝ) {r : ℕ} (hr : 0 < r) :
    let p := (eventEquiv N J).symm q
    let L := orders N J
    let M := orders N Jᶜ
    value M σ (shift L t₂) L (arcCenter M σ L β t₁ t₂) (u * s) (s / u) r p.1 p.2.val =
      ((diskHits N J σ q.val s β u t₁ t₂).card.descFactorial r : ℝ) /
        ((2 : ℝ) ^ J.card) ^ r := by
  dsimp only
  rw [← Fintype.card_coe J]
  refine fraction_eq _ _ _ _ _ hs hu hsep _ _ _ hr _ ?_
  intro τ
  rw [mem_diskHits, signedHit, signed_combine, signed_combine]
  rfl

/-- Mean of the observed ordered distinct disk-hit fraction, conditional
only on J. All input coordinates are counted with primitive multiplicity. -/
def diskMean (N : ι → ℕ) (J : Finset ι) (σ : ↥Jᶜ → Bool)
    (s β u t₁ t₂ : ℝ) (r : ℕ) : ℝ :=
  (∑ q : ↥(event N J), ((diskHits N J σ q.val s β u t₁ t₂).card.descFactorial r : ℝ) /
    ((2 : ℝ) ^ J.card) ^ r) / (event N J).card

theorem diskMean_eq (N : ι → ℕ) (J : Finset ι) (σ : ↥Jᶜ → Bool)
    {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (hsep : u * s < 1 / 2)
    (β t₁ t₂ : ℝ) {r : ℕ} (hr : 0 < r) :
    diskMean N J σ s β u t₁ t₂ r =
      eventMean N J σ (shift (orders N J) t₂)
        (arcCenter (orders N Jᶜ) σ (orders N J) β t₁ t₂) (u * s) (s / u) r := by
  unfold diskMean eventMean
  exact congrArg (fun x : ℝ => x / (event N J).card)
    (sum_congr rfl fun q _ => (value_eq_diskHits N J σ q hs hu hsep β t₁ t₂ hr).symm)

universe v

/-- Formula (4) for a single external sign row, uniformly in the real
basis shear, common shift and disk radius in the separated range. -/
theorem diskMean_eventually {δ d : ℝ} (hd : 0 ≤ d) (hd' : 2 * d < δ) :
    ∀ᶠ m : ℕ in Filter.atTop,
    ∀ (I : Type v) [Fintype I] [DecidableEq I] (N : I → ℕ),
      (∀ i, 3 ≤ N i) → Pairwise (fun i j => (N i).Coprime (N j)) →
      ∀ J : Finset I, δ * m ≤ (J.card : ℝ) → δ * m ≤ (Jᶜ.card : ℝ) →
        ∀ (σ : ↥Jᶜ → Bool) (s β u t₁ t₂ : ℝ) (r : ℕ),
          0 < s → 0 < u → u * s < 1 / 2 → 0 < r → r ≤ m →
          |diskMean N J σ s β u t₁ t₂ r -
            (u * s) * ∫ v in (-1 : ℝ)..1, profile (s / u) r v| ≤
            2 * (u * s) * exp (-δ / 128 * (m : ℝ)) +
              (1 + exp (-δ / 128 * (m : ℝ))) * exp (-d * (m : ℝ) * log m) := by
  filter_upwards [eventMean_eventually.{v} hd hd'] with m hm
  intro I _ _ N hN hc J hj hk σ s β u t₁ t₂ r hs hu hsep hr hrm
  rw [diskMean_eq N J σ hs hu hsep β t₁ t₂ hr]
  exact hm I N hN hc J hj hk σ _ _ u s r hu hs hsep.le hr hrm

end
end GrossCrossings.Directional.SignFiberDiskEvent
