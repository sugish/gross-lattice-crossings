import GrossCrossings.Directional.SignFiberSignPairs
import GrossCrossings.Directional.SignFiberHorizontalCRT

/-!
# Conditional horizontal concentration on arbitrary primitive rows

Restrict the independent local inputs to a block, use the signed CRT
equivalence on that block, and discard the constant multiplicity from
its complement. The resulting discrepancy and moment estimates require
no assumptions on arc counts or independence of signed sums.
-/

namespace GrossCrossings.Directional.SignFiberHorizontalLink

open MeasureTheory Finset SignFiberSignPairs SignFiberHorizontalCRT SignFiberGrid
  SignFiberHaarPair SignFiberHorizontal SignQuadruples
open scoped Classical
noncomputable section

section Projection

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem empirical_equiv (e : X ≃ Y) (f : X → Circle) (g : Y → Circle)
    (h : ∀ x, f x = g (e x)) : empirical f = empirical g := by
  rw [empirical, empirical, Fintype.card_congr e]
  congr 1
  refine Measure.ext fun s hs => ?_
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs, tsum_fintype, tsum_fintype]
  exact Fintype.sum_equiv e _ _ (fun x => by rw [h x])

private theorem empirical_fst [Nonempty X] [Nonempty Y] (f : X → Circle) :
    empirical (fun z : X × Y => f z.1) = empirical f := by
  refine Measure.ext fun s hs => ?_
  have h : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have he : (empirical (fun z : X × Y => f z.1)).real s = (empirical f).real s := by
    rw [real_empirical _ hs, real_empirical _ hs, Fintype.card_prod, Nat.cast_mul,
      Fintype.sum_prod_type, sum_comm]
    let g (x : X) : ℝ := if f x ∈ s then 1 else 0
    change (∑ _y : Y, ∑ x, g x) / _ = (∑ x, g x) / _
    rw [sum_const, card_univ, nsmul_eq_mul,
      mul_comm _ (Fintype.card Y : ℝ), mul_div_mul_left _ _ h]
  simpa only [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    congrArg ENNReal.ofReal he

/-- Restriction to any block preserves uniform weighting over the retained tuples. -/
theorem empirical_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    (J : Finset ι) (f : (∀ i : ↥J, Ω i.val) → Circle) :
    empirical (fun u : ∀ i, Ω i => f (fun i => u i.val)) = empirical f := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ J) Ω
  refine (empirical_equiv e _ (fun z => f z.1) (fun _ => rfl)).trans ?_
  exact empirical_fst f

end Projection

/-- One uniformly sampled primitive point on the prescribed row. -/
abbrev Row {n : ℕ} (y : Point n) := {u : Point n // u.val.2 = y.val.2}

instance row_nonempty {n : ℕ} (y : Point n) : Nonempty (Row y) := ⟨⟨y, rfl⟩⟩

variable {ι : Type*} [Fintype ι] (N : ι → ℕ) (hN : ∀ i, 0 < N i)
  (hc : Pairwise (fun i j => (N i).Coprime (N j)))
  (y : ∀ i, Point (N i))

/-- The horizontal projection of the ith input. -/
def abscissa (i : ι) (u : Row (y i)) : Circle :=
  (((u.val.val.1 : ℝ) / N i : ℝ) : Circle)

private def numeratorEquiv (Q D : ℕ) :
    Allowed Q D ≃ ↥(residues Q D) :=
  Equiv.subtypeEquivRight (fun i => by
    simp only [residues, mem_filter]
    exact and_congr_right (fun _ => Nat.coprime_comm))

private def rowEquiv : (∀ i, Row (y i)) ≃ GivenRows N y :=
  (Equiv.subtypePiEquivPi (p := fun i (x : Point (N i)) => x.val.2 = (y i).val.2)).symm

variable [DecidableEq ι]

include hN hc in
/-- The empirical law of the full signed sum, conditional on the fixed rows. -/
theorem empirical_full (a : ι → Bool) :
    empirical (fun u : ∀ i, Row (y i) => ∑ i, sign (a i) • abscissa N y i (u i)) =
      residueLaw (∏ i, N i) (divisor N y) := by
  let e := (rowEquiv N y).trans ((horizontalEquiv N hN hc a y).trans (numeratorEquiv _ _))
  unfold residueLaw
  refine empirical_equiv e _ _ (fun u => ?_)
  exact (horizontal_sum N hN hc a y (rowEquiv N y u)).symm

include hN hc in
/-- The exact conditional law for every subset of coordinates. The other
coordinates are integrated out at their actual multiplicities. -/
theorem empirical_block (a : ι → Bool) (J : Finset ι) :
    empirical (partialSum (abscissa N y) a J) =
      residueLaw (∏ i ∈ J, N i) (∏ i ∈ J, Nat.gcd (y i).val.2 (N i)) := by
  let f (u : ∀ i : ↥J, Row (y i.val)) :=
    ∑ i : ↥J, sign (a i.val) • abscissa N y i.val (u i)
  have he : partialSum (abscissa N y) a J =
      (fun u : ∀ i, Row (y i) => f (fun i => u i.val)) := by
    funext u
    exact sum_subtype J (fun _ => Iff.rfl)
      (fun i => sign (a i) • abscissa N y i (u i))
  rw [he, empirical_restrict (Ω := fun i => Row (y i)) J f,
    prod_subtype J (fun _ => Iff.rfl) N,
    prod_subtype J (fun _ => Iff.rfl) (fun i => Nat.gcd (y i).val.2 (N i))]
  exact empirical_full (fun i : ↥J => N i.val) (fun i => hN i.val)
    (hc.comp_of_injective Subtype.val_injective) (fun i => y i.val) (fun i => a i.val)

include hN hc in
/-- The arithmetic input to the sign-pair theorem holds for every prescribed row. -/
theorem coprime_blocks : CoprimeBlocks (abscissa N y) N := by
  intro a J _
  exact ⟨_, prod_dvd_prod_of_dvd _ _ (fun _ _ => Nat.gcd_dvd_right _ _),
    empirical_block N hN hc y a J⟩

section Concentration

variable [Nonempty ι] {ℓ : ℝ}

include hc in
/-- The first and second moments of the actual horizontal hit fraction,
uniformly over the prescribed vertical rows and the translated arc. -/
theorem row_moments (h₂ : ∀ i, 2 ≤ N i) (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 1) (c : Circle) :
    let X := fun u => (hits (abscissa N y) c ℓ u).card / (2 : ℝ) ^ Fintype.card ι
    |(∑ u, X u) / Fintype.card (∀ i, Row (y i)) - ℓ| ≤ rate (Fintype.card ι) ∧
    |(∑ u, (X u)^2) / Fintype.card (∀ i, Row (y i)) - ℓ^2| ≤
      4 * rate (Fintype.card ι) + 2 * (8/9 : ℝ) ^ Fintype.card ι :=
  moments_of_coprime h₂ (coprime_blocks N (fun i => (by decide : 0 < 2).trans_le (h₂ i)) hc y)
    hℓ hℓ' c

include hc in
/-- Ordered distinct horizontal tests in a fiber, without any arc or
independence hypotheses. The arc may have zero or full length. -/
theorem row_distinct (h₂ : ∀ i, 2 ≤ N i) (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 1) (c : Circle) (r : ℕ) :
    let j := Fintype.card ι
    |(∑ u, ((hits (abscissa N y) c ℓ u).card.descFactorial r : ℝ) /
      ((2 : ℝ) ^ j) ^ r) / Fintype.card (∀ i, Row (y i)) - ℓ ^ r| ≤
      (r : ℝ) * ((r : ℝ) - 1) / (2 * 2 ^ j) +
      (r : ℝ) * Real.sqrt (4 * rate j + 2 * (8/9 : ℝ) ^ j + 2 * ℓ * rate j) :=
  distinct_of_coprime h₂ (coprime_blocks N (fun i => (by decide : 0 < 2).trans_le (h₂ i)) hc y)
    hℓ hℓ' c r

end Concentration

end
end GrossCrossings.Directional.SignFiberHorizontalLink
