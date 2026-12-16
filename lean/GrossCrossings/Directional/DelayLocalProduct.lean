import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact averages of signed local factors

No positivity of the signs is required for the identities. The CRT
part applies to every finite family of pairwise coprime positive
moduli, hence in particular to distinct odd primes. At a zero
coordinate the local weight is 1 + χ rather than 1.
-/

open Finset
namespace GrossCrossings.Directional.DelayLocalProduct
noncomputable section

variable {ι : Type*}

/-- Weight for the subset of vanishing local coordinates. -/
def nu (χ : ι → ℝ) (S : Finset ι) : ℝ := ∏ i ∈ S, (1 + χ i)

/-- Product of the normalized local means. -/
def V (D : Finset ι) (d : ι → ℕ) (χ : ι → ℝ) : ℝ :=
  ∏ i ∈ D, (1 + χ i / d i)

/-- Expand the product by the subset of zero coordinates.
This is valid for arbitrary real χ, including negative values. -/
theorem subset_product [DecidableEq ι] (D : Finset ι) (d : ι → ℕ)
    (hd : ∀ i ∈ D, d i ≠ 0) (χ : ι → ℝ) :
    (∑ S ∈ D.powerset, nu χ S * ∏ i ∈ D \ S, ((d i : ℝ) - 1)) =
      (∏ i ∈ D, (d i : ℝ)) * V D d χ := by
  unfold nu V
  rw [← Finset.prod_add (fun i => 1 + χ i) (fun i => (d i : ℝ)-1),← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro i hi
  have h : (d i : ℝ) ≠ 0 := by exact_mod_cast hd i hi
  field_simp
  ring

/-- The value at zero is 1 + z. Each other coordinate contributes 1. -/
def weight {d : ℕ} (z : ℝ) (x : ZMod d) : ℝ := if x = 0 then 1 + z else 1

theorem sum_weight (d : ℕ) [NeZero d] (z : ℝ) :
    (∑ x : ZMod d, weight z x) = (d:ℝ) + z := by
  have h (x : ZMod d) : weight z x = 1 + if x = 0 then z else 0 := by
    by_cases hx : x = 0 <;> simp [weight,hx]
  simp_rw [h]
  rw [sum_add_distrib]
  simp [ZMod.card]

variable [Fintype ι] (d : ι → ℕ) (χ : ι → ℝ)
    (hc : Pairwise (fun i j => Nat.Coprime (d i) (d j)))

/-- Only those moduli where the residue is zero enter the product. -/
def rho (x : ZMod (∏ i, d i)) : ℝ :=
  nu χ (univ.filter (fun i => ZMod.prodEquivPi d hc x i = 0))

theorem rho_eq (x : ZMod (∏ i, d i)) :
    rho d χ hc x = ∏ i, weight (χ i) (ZMod.prodEquivPi d hc x i) := by
  unfold rho nu weight
  rw [prod_filter]

variable [∀ i, NeZero (d i)] [NeZero (∏ i, d i)]

/-- CRT summation over a complete period of the product of moduli. -/
theorem crt_sum :
    (∑ x : ZMod (∏ i, d i), rho d χ hc x) =
      ((∏ i, d i : ℕ) : ℝ) * V univ d χ := by
  classical
  let g : (∀ i, ZMod (d i)) → ℝ := fun x => ∏ i, weight (χ i) (x i)
  simp_rw [rho_eq]
  change (∑ x, g ((ZMod.prodEquivPi d hc).toEquiv x)) = _
  rw [(ZMod.prodEquivPi d hc).toEquiv.sum_comp g]
  unfold g
  rw [← Fintype.prod_sum (fun i x => weight (d := d i) (χ i) x)]
  simp_rw [sum_weight]
  rw [V,Nat.cast_prod,← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro i _
  have h : (d i : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (d i)
  field_simp

variable {F : ℕ} (hF : Nat.Coprime F (∏ i, d i))

/-- Select precisely the residues divisible by the auxiliary modulus F. -/
def selected (x : ZMod (F * ∏ i, d i)) : ℝ :=
  let y := ZMod.chineseRemainder hF x
  if y.1 = 0 then rho d χ hc y.2 else 0

/-- A complete period, including the additional divisibility constraint. -/
theorem selected_sum [NeZero F] :
    (∑ x : ZMod (F * ∏ i, d i), selected d χ hc hF x) =
      ((∏ i, d i : ℕ) : ℝ) * V univ d χ := by
  let g : ZMod F × ZMod (∏ i, d i) → ℝ :=
    fun y => if y.1 = 0 then rho d χ hc y.2 else 0
  change (∑ x, g ((ZMod.chineseRemainder hF).toEquiv x)) = _
  rw [(ZMod.chineseRemainder hF).toEquiv.sum_comp g, Fintype.sum_prod_type]
  unfold g
  rw [sum_comm]
  simp only [Fintype.sum_ite_eq']
  exact crt_sum d χ hc

/-- Every affine permutation, in particular a unit multiple followed
by translation, has the same normalized period sum V/F. -/
theorem affine_mean [NeZero F]
    (u : (ZMod (F * ∏ i, d i))ˣ) (b : ZMod (F * ∏ i, d i)) :
    (∑ x : ZMod (F * ∏ i, d i), selected d χ hc hF (u*x+b)) /
      ((F * ∏ i, d i : ℕ) : ℝ) = V univ d χ / F := by
  let e := u.mulLeft.trans (Equiv.addRight b)
  change (∑ x, selected d χ hc hF (e x)) / _ = _
  rw [e.sum_comp,selected_sum,Nat.cast_mul]
  have hw : ((∏ i, d i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (∏ i, d i)
  have hf : (F : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne F
  field_simp

end
end GrossCrossings.Directional.DelayLocalProduct
