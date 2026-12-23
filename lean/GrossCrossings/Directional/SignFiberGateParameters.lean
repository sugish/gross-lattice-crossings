import GrossCrossings.Directional.SignFiberGateDecay
import GrossCrossings.Directional.SignFiberGateNormalize
import GrossCrossings.Directional.SignFiberVerticalPattern
import GrossCrossings.Directional.SignFiberPins
import GrossCrossings.Directional.SignFiberPrime

/-!
# Arithmetic parameters for the external sign rows

The discrepancy estimate requires only pairwise coprime nontrivial orders.
The pair bound additionally uses odd primes. The first m odd primes supply
all these assumptions, as do their restrictions to any external block.
-/

namespace GrossCrossings.Directional.SignFiberGateParameters

open Finset Real SignFiberVerticalPattern SignFiberVerticalSection
  SignFiberVerticalDecay SignFiberPins
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ι → ℕ) (J : Finset ι)

/-- The three restrictions used by the two-row CRT estimate. -/
theorem gate_params (hc : Pairwise (fun i j => (N i).Coprime (N j)))
    (ho : ∀ i, Odd (N i)) (hp : ∀ i, (N i).Prime) :
    Pairwise (fun i j => (orders N Jᶜ i).Coprime (orders N Jᶜ j)) ∧
      (∀ i, (orders N Jᶜ i).Coprime 2) ∧ (∀ i, (orders N Jᶜ i).Prime) :=
  ⟨hc.comp_of_injective Subtype.val_injective,
    fun i => (Nat.coprime_two_left.mpr (ho i.val)).symm, fun i => hp i.val⟩

/-- All arithmetic assumptions for the consecutive odd-prime grid. -/
theorem odd_prime_params (m : ℕ) :
    (∀ i, 3 ≤ SignFiberPrime.O m i) ∧
    Pairwise (fun i j => (SignFiberPrime.O m i).Coprime (SignFiberPrime.O m j)) ∧
    (∀ i, Odd (SignFiberPrime.O m i)) ∧ (∀ i, (SignFiberPrime.O m i).Prime) := by
  refine ⟨SignFiberPrime.orders_ge_three 1, SignFiberPrime.pairwise_orders 1 m,
    SignFiberPrime.O_odd, ?_⟩
  intro i
  rw [SignFiberPrime.O_eq]
  exact SignFiberPrime.q_prime 1 i.val

/-- Exact dimension bookkeeping, including the all-free pattern. -/
theorem card_compl_add : Fintype.card ↥Jᶜ + J.card = Fintype.card ι := by
  rw [Fintype.card_coe, card_compl, Nat.sub_add_cancel (card_le_univ J)]

/-- The factorial lower bound for the external product suffices for
the discrepancy majorant, without assuming the orders are primes. -/
theorem decay (hN : ∀ i, 3 ≤ N i)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) :
    discrepancy (orders N Jᶜ) ≤ SignFiberGateDecay.Δ (Fintype.card ι) J.card := by
  unfold SignFiberGateDecay.Δ
  have hfac := factorial_le_product (orders N Jᶜ)
    (fun i => lt_of_lt_of_le (by decide : 1 < 3) (hN i.val))
    (hc.comp_of_injective Subtype.val_injective)
  have hd : Fintype.card ↥Jᶜ = Fintype.card ι - J.card := by rw [Fintype.card_coe, card_compl]
  rw [← hd]
  unfold discrepancy
  have hpos := Nat.factorial_pos (Fintype.card ↥Jᶜ)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr hfac))

/-- Pinning an external coordinate divides the full label count by 2^j. -/
theorem cast_pins (o : ↥Jᶜ) :
    ((pins o).card : ℝ) = SignFiberGateNormalize.R (Fintype.card ι) J.card := by
  unfold SignFiberGateNormalize.R SignFiberGateNormalize.M
  have hJ := card_compl_add J
  have ho := Fintype.card_pos_iff.mpr (show Nonempty ↥Jᶜ from ⟨o⟩)
  rw [card_pins, card_univ, Nat.cast_pow, Nat.cast_ofNat,
    eq_div_iff (by positivity : (2:ℝ)^J.card ≠ 0), ← pow_add]
  rw [show Fintype.card ↥Jᶜ - 1 + J.card = Fintype.card ι - 1 by omega]

end

end GrossCrossings.Directional.SignFiberGateParameters
