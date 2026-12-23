import GrossCrossings.Directional.SignFiberSignedCRT

/-!
# The horizontal law on prescribed vertical rows

For §2 of `poisson-fiber-inputs.md`, fix any attainable vector of second
coordinates. The signed horizontal numerator is uniform modulo the product
order Q subject to being coprime to the product of the local row gcds D.
No hypothesis that the prescribed rows are killed by two is needed.
-/

namespace GrossCrossings.Directional.SignFiberHorizontalCRT

open Finset SignFiberGrid SignFiberSignedCRT SignQuadruples
open scoped Classical
noncomputable section

private theorem row_lt {n : ℕ} (x : Point n) : x.val.2 < n :=
  mem_range.mp (mem_product.mp (mem_filter.mp x.property).1).2

private theorem cast_row_inj {n : ℕ} {x y : Point n}
    (h : (x.val.2 : ZMod n) = (y.val.2 : ZMod n)) : x.val.2 = y.val.2 := by
  simpa only [ZMod.val_natCast_of_lt (row_lt x), ZMod.val_natCast_of_lt (row_lt y)]
    using congrArg ZMod.val h

private theorem coprime_row (a b n : ℕ) :
    (Nat.gcd b n).Coprime a ↔ IsCoprime (a : ZMod n) (b : ZMod n) := by
  rw [primitive_iff, Nat.coprime_comm, Nat.Coprime, Nat.Coprime, Nat.gcd_assoc]

variable {ι : Type*} [Fintype ι] (N : ι → ℕ)
  (hN : ∀ i, 0 < N i) (hc : Pairwise (fun i j => (N i).Coprime (N j)))
  (σ : ι → Bool)

/-- The vertical numerator determines and is determined by all input rows. -/
theorem row_iff (x y : ∀ i, Point (N i)) :
    (signedEquiv N hN hc σ x).val.2 = (signedEquiv N hN hc σ y).val.2 ↔
      ∀ i, (x i).val.2 = (y i).val.2 := by
  constructor
  · intro h i
    apply cast_row_inj
    apply (factor N hc σ i).isUnit.mul_left_cancel
    rw [← row_mod N hN hc σ x, ← row_mod N hN hc σ y, h]
  · intro h
    apply cast_row_inj
    apply (ZMod.prodEquivPi N hc).injective
    funext i
    rw [ZMod.prodEquivPi_apply, ZMod.prodEquivPi_apply, map_natCast, map_natCast,
      row_mod, row_mod, h i]

/-- Product of the row gcds. -/
def divisor (y : ∀ i, Point (N i)) : ℕ := ∏ i, Nat.gcd (y i).val.2 (N i)

theorem divisor_dvd (y : ∀ i, Point (N i)) : divisor N y ∣ ∏ i, N i :=
  prod_dvd_prod_of_dvd _ _ fun _ _ => Nat.gcd_dvd_right _ _

/-- The admissibility test depends only on the original row gcds. -/
theorem admissible (y : ∀ i, Point (N i)) (a : ℕ) :
    (Nat.gcd (signedEquiv N hN hc σ y).val.2 (∏ i, N i)).Coprime a ↔
      (divisor N y).Coprime a := by
  rw [coprime_row, primitive_iff, Nat.coprime_prod_right_iff, divisor,
    Nat.coprime_prod_left_iff]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [← primitive_iff, row_mod, IsCoprime.mul_right_iff, coprime_row]
  have hu : IsCoprime (a : ZMod (N i)) (factor N hc σ i : ZMod (N i)) :=
    ⟨0, ↑(factor N hc σ i)⁻¹, by simp⟩
  exact and_iff_right hu

/-- Inputs conditioned on the rows of an arbitrary attainable sample. -/
abbrev GivenRows (y : ∀ i, Point (N i)) :=
  {x : ∀ i, Point (N i) // ∀ i, (x i).val.2 = (y i).val.2}

/-- Residues modulo Q coprime to D, in their canonical interval. -/
abbrev Allowed (Q D : ℕ) := ↥((range Q).filter D.Coprime)

private def rowEquiv {Q D : ℕ} (z : Point Q)
    (h : ∀ a, (Nat.gcd z.val.2 Q).Coprime a ↔ D.Coprime a) :
    {u : Point Q // u.val.2 = z.val.2} ≃ Allowed Q D := by
  refine
    { toFun := fun u => ⟨u.val.val.1, ?_⟩
      invFun := fun a => ⟨⟨(a.val, z.val.2), ?_⟩, rfl⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨hm, hp⟩ := mem_filter.mp u.val.property
    refine mem_filter.mpr ⟨(mem_product.mp hm).1, (h _).mp ?_⟩
    rw [u.property] at hp
    exact (show Nat.Coprime _ _ from hp).symm
  · obtain ⟨hm,hp⟩ := mem_filter.mp a.property
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hm,mem_range.mpr (row_lt z)⟩, ?_⟩
    exact ((h _).mpr hp).symm
  · intro u
    exact Subtype.ext (Subtype.ext (Prod.ext rfl u.property.symm))
  · intro a
    exact Subtype.ext rfl

/-- Exact conditional horizontal law on the primitive product space. -/
def horizontalEquiv (y : ∀ i, Point (N i)) :
    GivenRows N y ≃ Allowed (∏ i, N i) (divisor N y) :=
  (Equiv.subtypeEquiv (signedEquiv N hN hc σ) (fun x => (row_iff N hN hc σ x y).symm)).trans
    (rowEquiv _ (admissible N hN hc σ y))

/-- The uniform residue under this equivalence gives the actual signed
horizontal sum on the circle. -/
theorem horizontal_sum (y : ∀ i, Point (N i)) (x : GivenRows N y) :
    (↑(((horizontalEquiv N hN hc σ y x).val : ℝ) / (∏ i, N i : ℕ)) : AddCircle (1 : ℝ)) =
      ∑ i, sign (σ i) • (↑(((x.val i).val.1 : ℝ) / N i) : AddCircle (1 : ℝ)) :=
  abscissa_signedEquiv N hN hc σ x.val

include hN hc in
/-- Conditional expectations over the row event reduce to unweighted
sums over the admissible numerators. -/
theorem horizontal_mean (y : ∀ i, Point (N i)) (f : AddCircle (1 : ℝ) → ℝ) :
    (∑ x : GivenRows N y, f (∑ i, sign (σ i) •
        (↑(((x.val i).val.1 : ℝ) / N i) : AddCircle (1 : ℝ)))) /
      Fintype.card (GivenRows N y) =
    (∑ a ∈ (range (∏ i, N i)).filter (divisor N y).Coprime,
        f (↑((a : ℝ) / (∏ i, N i : ℕ)))) /
      ((range (∏ i, N i)).filter (divisor N y).Coprime).card := by
  simp_rw [← horizontal_sum N hN hc σ y]
  rw [Fintype.card_congr (horizontalEquiv N hN hc σ y), Fintype.card_coe]
  congr 1
  exact (Equiv.sum_comp (horizontalEquiv N hN hc σ y)
    (fun a => f (↑((a.val : ℝ) / (∏ i, N i : ℕ))))).trans (Finset.sum_attach
      ((range (∏ i, N i)).filter (divisor N y).Coprime)
      (fun a => f (↑((a : ℝ) / (∏ i, N i : ℕ)))))

end

end GrossCrossings.Directional.SignFiberHorizontalCRT
