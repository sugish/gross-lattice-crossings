import GrossCrossings.Directional.FrobeniusExponents
import GrossCrossings.Directional.FrobeniusSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the zero-residue contribution for a fixed divisor

For each total exponent s, the ratio X = J / k is constant. A coordinate
with 2^j ≤ X contributes at most 1 + log₂ X choices. The fixed total
eliminates one of the remaining coordinates.
-/

namespace GrossCrossings.Directional.FrobeniusGrouped

noncomputable section

def logFactor : ℝ := 1 + (Real.log 2)⁻¹

def sliceFactor (n : ℕ) : ℝ := n * logFactor * logFactor ^ (n - 2)

/-- An explicit constant depending only on the dimension. -/
def C (n : ℕ) : ℝ := sliceFactor n * (6 * n)

private theorem logFactor_pos : 0 < logFactor := by
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold logFactor
  positivity

theorem C_nonneg (n : ℕ) : 0 ≤ C n := by
  have ht := logFactor_pos
  unfold C sliceFactor
  positivity

private theorem index_le {j : ℕ} {X : ℝ} (h : (2 : ℝ) ^ j ≤ X) :
    j ≤ ⌊Real.log X / Real.log 2⌋₊ := by
  apply Nat.le_floor
  rw [le_div_iff₀ (Real.log_pos (show (1 : ℝ) < 2 by norm_num)), ← Real.log_pow]
  exact Real.log_le_log (by positivity) h

private theorem choices_le {X : ℝ} (hx : 1 ≤ X) :
    (⌊Real.log X / Real.log 2⌋₊ : ℝ) + 1 ≤ logFactor * (1 + Real.log X) := by
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_nonneg hx
  have hf := Nat.floor_le (div_nonneg hlog ht.le)
  apply (add_le_add_left hf 1).trans
  unfold logFactor
  rw [div_eq_mul_inv]
  linarith [inv_pos.mpr ht]

/-- The price for the distinguished coordinate is logarithmic in X.
The power on the other logarithm is zero when the dimension is two. -/
theorem slice_le {ι : Type*} [Fintype ι] (hn : 2 ≤ Fintype.card ι)
    {K X : ℝ} (hk : 1 ≤ K) (hx : 1 ≤ X) {s : ℕ} (A : Finset (ι → ℕ))
    (hs : ∀ j ∈ A, ∑ i, j i = s) (hbox : ∀ j ∈ A, ∀ i, (2 : ℝ) ^ j i ≤ K)
    (hsmall : ∀ j ∈ A, ∃ i, (2 : ℝ) ^ j i ≤ X) :
    (A.card : ℝ) ≤ sliceFactor (Fintype.card ι) * (1 + Real.log K) ^ (Fintype.card ι - 2) *
      (1 + Real.log X) := by
  have hf := FrobeniusExponents.card_le_of_exists_small A hn
    (fun j hj i => index_le (hbox j hj i)) hs
    (fun j hj => (hsmall j hj).imp fun _ h => index_le h)
  have ht := logFactor_pos
  have hxlog := Real.log_nonneg hx
  have hklog := Real.log_nonneg hk
  let n := Fintype.card ι
  calc
    (A.card : ℝ) ≤ n * ((⌊Real.log X / Real.log 2⌋₊ : ℝ) + 1) *
        ((⌊Real.log K / Real.log 2⌋₊ : ℝ) + 1) ^ (n - 2) := by exact_mod_cast hf
    _ ≤ n * (logFactor * (1 + Real.log X)) *
        (logFactor * (1 + Real.log K)) ^ (n - 2) := by
      gcongr
      · exact choices_le hx
      · exact choices_le hk
    _ = sliceFactor n * (1 + Real.log K) ^ (n - 2) * (1 + Real.log X) := by
      unfold sliceFactor
      rw [mul_pow]
      ring

/-- For a fixed k, group by the total exponent and sum the resulting
logarithmically weighted geometric series. Only the two box conditions
are needed. The set of total exponents may have gaps. -/
theorem sum_le {ι : Type*} [Fintype ι] (hn : 2 ≤ Fintype.card ι)
    {Y : ℝ} {k : ℕ} (hY : 0 < Y) (hk : 1 ≤ k) (S : Finset (ι → ℕ))
    (hS : ∀ j ∈ S, (∀ i, (2 : ℕ) ^ j i ≤ k) ∧
      ∃ i, (k : ℝ) * (2 : ℝ) ^ j i ≤
        Y * (2 : ℝ) ^ ((↑(∑ a, j a) : ℝ) / Fintype.card ι)) :
    ∑ j ∈ S, (k : ℝ) / (Y * (2 : ℝ) ^ ((↑(∑ a, j a) : ℝ) / Fintype.card ι)) ≤
      C (Fintype.card ι) * (1 + Real.log k) ^ (Fintype.card ι - 2) := by
  classical
  let n := Fintype.card ι
  let total := fun j : ι → ℕ => ∑ i, j i
  let J := fun s : ℕ => Y * (2 : ℝ) ^ ((s : ℝ) / n)
  let X := fun s : ℕ => J s / k
  let M := sliceFactor n * (1 + Real.log k) ^ (n - 2)
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp := zero_lt_one.trans_le hk₁
  have hm : 0 ≤ M := by
    have ht := logFactor_pos
    have hl := Real.log_nonneg hk₁
    unfold M sliceFactor
    positivity
  have hsmall (j) (hj : j ∈ S) : ∃ i, (2 : ℝ) ^ j i ≤ X (total j) := by
    obtain ⟨i, hi⟩ := (hS j hj).2
    exact ⟨i, (le_div_iff₀ hkp).mpr ((mul_comm _ _).trans_le hi)⟩
  have hx (s) (hs : s ∈ S.image total) : 1 ≤ X s := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨i, hi⟩ := hsmall j hj
    exact (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hi
  have hgeo : ∑ s ∈ S.image total, (1 + Real.log (X s)) / X s ≤ 6 * n :=
    FrobeniusSum.sum_le (n := n) (by unfold n; omega) hY hkp _ hx
  calc
    ∑ j ∈ S, (k : ℝ) / J (total j) =
        ∑ s ∈ S.image total, (S.filter fun j => total j = s).card • ((k : ℝ) / J s) :=
      Finset.sum_comp (s := S) (fun s => (k : ℝ) / J s) total
    _ ≤ M * ∑ s ∈ S.image total, (1 + Real.log (X s)) / X s := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s hs
      have hc : ((S.filter fun j => total j = s).card : ℝ) ≤ M * (1 + Real.log (X s)) := by
        refine slice_le hn hk₁ (hx s hs) (s := s) _ (fun _ hj => (Finset.mem_filter.mp hj).2)
          (fun j hj i => ?_) (fun j hj => ?_)
        · exact_mod_cast (hS j (Finset.mem_filter.mp hj).1).1 i
        · rw [← (Finset.mem_filter.mp hj).2]
          exact hsmall j (Finset.mem_filter.mp hj).1
      have hpos := zero_lt_one.trans_le (hx s hs)
      rw [nsmul_eq_mul, show (k : ℝ) / J s = (X s)⁻¹ from (inv_div _ _).symm,
        div_eq_mul_inv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr hpos.le)
    _ ≤ M * (6 * n) := mul_le_mul_of_nonneg_left hgeo hm
    _ = C n * (1 + Real.log k) ^ (n - 2) := by
      unfold C M
      ring

end

end GrossCrossings.Directional.FrobeniusGrouped
