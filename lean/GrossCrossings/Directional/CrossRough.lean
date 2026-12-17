import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Finset

namespace GrossCrossings.Directional.CrossRough

/-!
# A finite second moment test for rough cofactors

Each entry has its own index, so entries sharing a row, prime or cofactor
retain their original multiplicities. The first moment and the upper bound
on the good pairs are inputs. The latter is the analytic estimate still needed.
-/

noncomputable section

variable {ι α : Type*}

/-- Check all six coprimalities between the two row moduli and the two columns. -/
def coprimePair (q n : α → ℕ) (a b : α) : Prop :=
  (q a).Coprime (n a) ∧ (q b).Coprime (n b) ∧ (q a).Coprime (q b) ∧
  (q a).Coprime (n b) ∧ (n a).Coprime (q b) ∧ (n a).Coprime (n b)

instance (q n : α → ℕ) : DecidableRel (coprimePair q n) := by
  intro a b
  unfold coprimePair
  infer_instance

variable (F : ι → Finset α) (w : α → ℝ) (ok : α → α → Prop) [DecidableRel ok]

def mass (i : ι) : ℝ := ∑ a ∈ F i, w a

def good (i : ι) : ℝ :=
  ∑ a ∈ F i, ∑ b ∈ F i, if ok a b then w a * w b else 0

def bad (i : ι) : ℝ :=
  ∑ a ∈ F i, ∑ b ∈ F i, if ok a b then 0 else w a * w b

/-- Exact decomposition of each square into two sums over ordered pairs. -/
theorem bin_square (i : ι) :
    (mass F w i)^2 = good F w ok i + bad F w ok i := by
  unfold mass good bad
  rw [sq, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  split <;> simp

/-- A uniform bound on the weight of bad partners for one entry suffices. -/
theorem bad_part_le (S : Finset ι) {δ : ℝ}
    (hw : ∀ i ∈ S, ∀ a ∈ F i, 0 ≤ w a)
    (hl : ∀ i ∈ S, ∀ a ∈ F i, (∑ b ∈ F i, if ok a b then 0 else w b) ≤ δ) :
    (∑ i ∈ S, bad F w ok i) ≤ (∑ i ∈ S, mass F w i) * δ := by
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  unfold bad mass
  rw [sum_mul]
  refine sum_le_sum fun a ha => ?_
  simpa only [mul_sum, mul_ite, mul_zero] using
    mul_le_mul_of_nonneg_left (hl i hi a ha) (hw i hi a ha)

theorem bin_cauchy (S : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ S, x i)^2 ≤ (S.card : ℝ) * ∑ i ∈ S, (x i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) x

/-- The tangent inequality at B also works if the first moment is below zero. -/
theorem deficit (S : Finset ι) (x : ι → ℝ) {B D η ε : ℝ} (hB : 0 < B)
    (first : B - ε ≤ D + ∑ i ∈ S, x i)
    (second : (S.card : ℝ) * (∑ i ∈ S, (x i)^2) ≤ B^2 - η + ε) :
    (η - ε) / (2 * B) - ε ≤ D := by
  have hsq := (bin_cauchy S x).trans second
  have hlin := mul_le_mul_of_nonneg_left first hB.le
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < 2 * B)]
  linarith only [hsq, hlin, sq_nonneg (B - ∑ i ∈ S, x i)]

/-- Separate estimates for all good and bad pairs imply the deficit bound. -/
theorem rough_test (S : Finset ι) {B D η ε : ℝ} (hB : 0 < B)
    (first : B - ε ≤ D + ∑ i ∈ S, mass F w i)
    (hg : (S.card : ℝ) * (∑ i ∈ S, good F w ok i) ≤ B^2 - η)
    (hb : (S.card : ℝ) * (∑ i ∈ S, bad F w ok i) ≤ ε) :
    (η - ε) / (2 * B) - ε ≤ D := by
  apply deficit S _ hB first
  simp only [bin_square F w ok, sum_add_distrib, mul_add]
  exact add_le_add hg hb

/-- Conditional mean at a sieving prime. The factor is ℓ rather than one
for divisors containing ℓ, since we have conditioned on divisibility by ℓ. -/
def conditional (E : Finset ℕ) (lam : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  ∑ d ∈ E, (lam d / d) * (if ℓ ∣ d then (ℓ : ℝ) else 1)

private theorem support_log (P E : Finset ℕ)
    (hP : ∀ ℓ ∈ P, 1 < ℓ)
    (hE : ∀ d ∈ E, d = ∏ ℓ ∈ P.filter (fun l => l ∣ d), ℓ)
    (d : ℕ) (hd : d ∈ E) :
      Real.log d = ∑ ℓ ∈ P, if ℓ ∣ d then Real.log ℓ else 0 := by
    have hd' := congrArg (fun n : ℕ => (n : ℝ)) (hE d hd)
    simp only [Nat.cast_prod] at hd'
    rw [hd', ← sum_filter, Real.log_prod]
    intro ℓ hℓ
    exact_mod_cast (Nat.zero_lt_of_lt (hP ℓ (mem_filter.mp hℓ).1)).ne'

/-- Equivalent direct calculation for the extra mass in the CRT model:
the conditional density on multiples of d is the displayed factor divided
by d. The identity here is written after multiplying through by d. -/
theorem crt_rebalance (P E : Finset ℕ) (C : ℝ)
    (hP : ∀ ℓ ∈ P, 1 < ℓ)
    (hE : ∀ d ∈ E, d = ∏ ℓ ∈ P.filter (fun l => l ∣ d), ℓ)
    (d : ℕ) (hd : d ∈ E) :
    C - Real.log d +
      (∑ ℓ ∈ P, Real.log ℓ / (ℓ - 1 : ℝ) * (if ℓ ∣ d then (ℓ : ℝ) else 1)) =
    C + ∑ ℓ ∈ P, Real.log ℓ / (ℓ - 1 : ℝ) := by
  have hi : (∑ ℓ ∈ P, Real.log ℓ / (ℓ - 1 : ℝ) * (if ℓ ∣ d then (ℓ : ℝ) else 1)) =
      (∑ ℓ ∈ P, Real.log ℓ / (ℓ - 1 : ℝ)) + Real.log d := by
    rw [support_log P E hP hE d hd, ← sum_add_distrib]
    refine sum_congr rfl fun ℓ hℓ => ?_
    have hl : (1 : ℝ) < ℓ := by exact_mod_cast hP ℓ hℓ
    split
    · linarith only [div_mul_cancel₀ (Real.log ℓ) (sub_pos.mpr hl).ne']
    · simp
  rw [hi]
  ring

/-- Assume the support consists of products of distinct primes from P.
A nonpositive conditional mean for each sieving prime gives a favorable
logarithmic correction. The coefficients themselves may have either sign. -/
theorem log_correction (P E : Finset ℕ) (lam : ℕ → ℝ)
    (hP : ∀ ℓ ∈ P, 1 < ℓ)
    (hE : ∀ d ∈ E, d = ∏ ℓ ∈ P.filter (fun l => l ∣ d), ℓ)
    (hc : ∀ ℓ ∈ P, conditional E lam ℓ ≤ 0) :
    (∑ d ∈ E, lam d / d) * (∑ ℓ ∈ P, Real.log ℓ / (ℓ - 1 : ℝ)) ≤
      -(∑ d ∈ E, (lam d / d) * Real.log d) := by
  let A := ∑ d ∈ E, lam d / d
  let b (ℓ : ℕ) := ∑ d ∈ E, if ℓ ∣ d then lam d / d else 0
  have hswap : (∑ d ∈ E, (lam d / d) * Real.log d) =
      ∑ ℓ ∈ P, b ℓ * Real.log ℓ := by
    unfold b
    simp only [sum_mul]
    rw [sum_comm (s := P)]
    refine sum_congr rfl fun d hd => ?_
    rw [support_log P E hP hE d hd, mul_sum]
    refine sum_congr rfl fun ℓ _ => ?_
    split <;> simp
  rw [hswap, mul_sum, ← sum_neg_distrib]
  refine sum_le_sum fun ℓ hℓ => ?_
  have hl : (1 : ℝ) < ℓ := by exact_mod_cast hP ℓ hℓ
  have hid : A + (ℓ - 1 : ℝ) * b ℓ = conditional E lam ℓ := by
    unfold A b conditional
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    split <;> ring
  have he := hid.le.trans (hc ℓ hℓ)
  rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hl)]
  linarith only [mul_nonpos_of_nonpos_of_nonneg he (Real.log_nonneg hl.le)]

theorem rough_constants :
    (0.30 : ℝ) / 0.075 = 4 ∧ (0.624 + 0.30 : ℝ) / 0.075 = 12.32 ∧
    ((0.624 + 0.30 : ℝ) / 0.075 + 1) = 13.32 ∧
    (0.075 : ℝ) < 1 - (0.624 + 0.30) ∧ (0.24 : ℝ) / 8 - 0.029 = 0.001 := by
  norm_num

end

end GrossCrossings.Directional.CrossRough
