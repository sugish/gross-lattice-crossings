import GrossCrossings.Directional.SourceMassBlocks
import GrossCrossings.Directional.PartnerScaleProbability
import GrossCrossings.Directional.PartnerScaleMean

/-!
# The grouped unit weights on the partner grid

Each source row uses all its labels. Bounds on a subset P of the rows
suffice for the lower bound on the complete grid s. The loss from
nontrivial collisions is expressed as a dimensionless error.
-/

namespace GrossCrossings.Directional.SourceMass

open Finset CriticalEnergy CriticalEnergy.Tail

noncomputable section

variable (S : ℕ → Finset Label) (w : ℕ → Label → ℝ)

/-- The source weight W(D,j), zero for nonunits. The extension at
D = 0 is irrelevant because its range of numerators is empty. -/
def weight (D j : ℕ) : ℝ :=
  if h : D = 0 then 0 else
    letI : NeZero D := ⟨h⟩
    if IsUnit (j : ZMod D) then
      (D:ℝ) * ‖coefficient (S D) Label.form (w D) (j : ZMod D)‖^2 else 0

theorem weight_nonneg (D j : ℕ) : 0 ≤ weight S w D j := by
  unfold weight
  split
  · exact le_rfl
  split <;> positivity

theorem weight_sum (D : ℕ) :
    (∑ j ∈ range D, weight S w D j) = unitWeight D (S D) Label.form (w D) := by
  by_cases h : D = 0
  · simp [h, unitWeight]
  let : NeZero D := ⟨h⟩
  have hr : (∑ j ∈ range D, weight S w D j) = ∑ j : ZMod D, weight S w D j.val := by
    symm
    refine sum_bij (fun j _ => j.val) (fun j _ => mem_range.mpr j.val_lt)
      (fun _ _ _ _ he => ZMod.val_injective _ he) ?_ (fun _ _ => rfl)
    exact fun j hj => ⟨↑j, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hj)⟩
  rw [hr, unitWeight, dif_neg h, energy, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  simp only [weight, dif_neg h, ZMod.natCast_zmod_val]

def rate (D M U H L : ℕ) : ℝ :=
  (D.primeFactors.card:ℝ) * D.divisors.card *
    (144 * ((U:ℝ)^2 / D) + 144 * (U * (M:ℝ) / D) +
      9 * ((((U:ℝ)+H)*(2*(L:ℝ)^2))^2 / D + 1/L))

theorem rate_nonneg (D M U H L : ℕ) : 0 ≤ rate D M U H L := by
  unfold rate
  positivity

theorem loss_eq (D M U H L m n : ℕ) (A : ℝ) (hD : 0 < D) :
    loss D M U H L m n A = (m:ℝ)^2 * A^2 *
      (2*n*reciprocal D + (U:ℝ)^2 * rate D M U H L) := by
  have hn : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  unfold loss rate sliceCost
  simp only [div_eq_mul_inv]
  have hh : (D:ℝ) * (D:ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn
  linear_combination (9 * (m:ℝ)^2 * A^2 * D.primeFactors.card *
    D.divisors.card * (U:ℝ)^2 * (L:ℝ)⁻¹) * hh

variable {S w}
variable {D M U H L : ℕ} {A c m n ε δ : ℝ} {P s : Finset ℕ}

/-- All finite data needed from one row. The diagonal bound only
involves the original nonnegative vector test. -/
structure Selected (S : ℕ → Finset Label) (w : ℕ → Label → ℝ)
    (D M U H L : ℕ) (A c m n ε : ℝ) : Prop where
  odd : Odd D
  weights : ∀ i ∈ S D, 0 ≤ w D i ∧ w D i ≤ A
  diagonal : c * (U:ℝ)^2 ≤ ∑ i ∈ S D, w D i^2
  primes : reciprocal D ≤ ε
  support : ∃ (B : Finset Block) (V : Finset Diagonal.Vec),
    Row B D M U H L ∧ Short V U ∧
    (∀ i ∈ S D, block i ∈ B) ∧ (∀ i ∈ S D, vector i ∈ V) ∧
    (B.card:ℝ) ≤ m ∧ (V.card:ℝ) ≤ n * (U:ℝ)^2

/-- A row with small reciprocal-prime sum retains at least half the
specified diagonal scale whenever the displayed numerical budget holds. -/
theorem selected_row (hg : Selected S w D M U H L A c m n ε) (hL : 0 < L)
    (hr : rate D M U H L ≤ δ)
    (hbudget : m^2 * A^2 * (2*n*ε + δ) ≤ c/2) :
    c/2 * (U:ℝ)^2 ≤ ∑ j ∈ range D, weight S w D j := by
  obtain ⟨B,V,hrow,hs,hB,hV,hb,hv⟩ := hg.support
  have hD : 0 < D := by obtain ⟨x,hx⟩ := hg.odd; omega
  have hp : 0 ≤ reciprocal D := by unfold reciprocal; positivity
  have he : loss D M U H L B.card V.card A ≤ c/2 * (U:ℝ)^2 := by
    rw [loss_eq _ _ _ _ _ _ _ _ hD]
    calc
      _ ≤ m^2 * A^2 * (2*(n * (U:ℝ)^2)*ε + (U:ℝ)^2 * δ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2)
          (sq_nonneg A)) (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num))
            hg.primes hp (mul_nonneg (by norm_num) ((Nat.cast_nonneg _).trans hv)))
          (mul_le_mul_of_nonneg_left hr (sq_nonneg _)))
          (add_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (rate_nonneg ..))) (by positivity)
      _ = m^2 * A^2 * (2*n*ε + δ) * (U:ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (sq_nonneg _)
  rw [weight_sum]
  exact le_trans (by linarith only [hg.diagonal, he])
    (row_lower hrow hg.odd hL hs hB hV hg.weights)

/-- Lower bound on the full source sum from any selected subset. -/
theorem total_lower (hP : P ⊆ s)
    (hg : ∀ D ∈ P, Selected S w D M U H L A c m n ε) (hL : 0 < L)
    (hr : ∀ D ∈ P, rate D M U H L ≤ δ)
    (hbudget : m^2 * A^2 * (2*n*ε + δ) ≤ c/2) :
    P.card * (c/2 * (U:ℝ)^2) ≤ PartnerScale.total s (weight S w) := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum fun D hD => selected_row (hg D hD) hL (hr D hD) hbudget).trans
    (sum_le_sum_of_subset_of_nonneg hP fun D _ _ => sum_nonneg fun j _ => weight_nonneg S w D j)

/-- A lower bound on partner unit mass is needed only on the same
selected rows. The count on the left includes every row and numerator. -/
theorem smooth_mass_lower (hP : P ⊆ s)
    (hg : ∀ D ∈ P, Selected S w D M U H L A c m n ε) (hL : 0 < L)
    (hr : ∀ D ∈ P, rate D M U H L ≤ δ)
    (hbudget : m^2 * A^2 * (2*n*ε + δ) ≤ c/2)
    (mult : ℕ → ℕ) {x R I J : ℝ} (hx : 0 ≤ x) (hi : 0 ≤ I) (hj : 0 ≤ J)
    (hpartner : ∀ D ∈ P, J ≤ PartnerScale.unitMass s mult D) :
    P.card * (c/2 * (U:ℝ)^2) * (x/R^2 * I * J) ≤
      ∑ D ∈ s, ∑ j ∈ range D, weight S w D j * PartnerScale.smoothMean s mult x R I D := by
  have hW := total_lower (s := P) (subset_refl _) hg hL hr hbudget
  refine (mul_le_mul_of_nonneg_right hW (by positivity : 0 ≤ x/R^2 * I * J)).trans ?_
  rw [PartnerScale.total, sum_mul]
  refine le_trans (sum_le_sum fun D hD => ?_) (sum_le_sum_of_subset_of_nonneg hP ?_)
  · rw [sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hpartner D hD) (by positivity)) (weight_nonneg S w D j)
  intro D _ _
  have hp : 0 ≤ PartnerScale.unitMass s mult D := by
    unfold PartnerScale.unitMass
    exact sum_nonneg fun _ _ => by positivity
  exact sum_nonneg fun j _ => mul_nonneg (weight_nonneg S w D j)
    (mul_nonneg (by positivity) hp)

end
end GrossCrossings.Directional.SourceMass
