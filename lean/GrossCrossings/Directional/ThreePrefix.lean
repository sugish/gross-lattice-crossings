import GrossCrossings.Directional.ThreeBudget
import GrossCrossings.Directional.ThreeSelector
import Mathlib.NumberTheory.PrimeCounting

/-!
# One choice on all prefixes of the odd primes

The arithmetic budget comes from the actual ordered prime sequence.
The mean-square discrepancy bounds remain inputs. At a positive atom
minimizing the joint objective, all tests obey their individual bounds,
including zero budgets.
-/

namespace GrossCrossings.Directional.ThreePrefix

open Finset ThreeSelector

noncomputable section

def oddPrime (i : ℕ) : ℕ := Nat.nth Nat.Prime (i+1)

theorem oddPrime_prime (i : ℕ) : (oddPrime i).Prime :=
  Nat.prime_nth_prime (i+1)

theorem oddPrime_ge (i : ℕ) : 3 ≤ oddPrime i :=
  le_trans (by omega : 3 ≤ i+1+2) (Nat.add_two_le_nth_prime (i+1))

/-- At zero we use the extension 4. -/
abbrev mass : ℕ → ℝ := ThreeBudget.a oddPrime

theorem mass_eq {m : ℕ} (hm : 1 ≤ m) :
    mass m = (∏ i ∈ range m, (((oddPrime i : ℝ)^2 - 1) / ((oddPrime i : ℝ)^3 - 1))) /
      ((2 : ℝ)^(m-1))^2 := ThreeBudget.a_eq oddPrime hm

variable {Ω A : Type*} [Fintype Ω] [Fintype A] {w : Ω → ℝ} {p : ℝ} {K : ℕ}

/-- The same assignment works at every prefix m ≤ K. -/
theorem choose_primes {E : ℕ → Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hw₁ : ∑ ω, w ω = 1)
    (hp : 0 < p) (hK : 1 ≤ p * mass K)
    (he : ∀ m ≤ K, ∑ ω, w ω * (E m ω)^2 ≤ 16 * (mass m / p)) :
    ∃ ω, 0 < w ω ∧ ∀ m ≤ K,
      |E m ω| ≤ 6 * (((K-m : ℕ) : ℝ)+1) * Real.sqrt (mass m / p) ∧
      |E m ω| / mass m ≤ 12 / Real.sqrt (Real.sqrt (p * mass m)) := by
  obtain ⟨ω, hwω, hω⟩ := choose_prefix (E := fun i : Fin (K+1) => E i.val)
    hw hw₁ hp (ThreeBudget.step oddPrime_ge) hK
    (fun i => he i.val (Nat.le_of_lt_succ i.isLt))
  exact ⟨ω, hwω, fun m hm => hω ⟨m,Nat.lt_succ_of_le hm⟩⟩

/-- Zero denominators contribute zero. Each nonzero denominator is
the full bound for the corresponding mean square. -/
def objective (α b : A → ℝ) (E : A → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, α i * (E i ω)^2 / (16 * b i)

variable {α b : A → ℝ} {E : A → Ω → ℝ}

theorem objective_mean_le (hb : ∀ i, 0 ≤ b i)
    (ha : ∀ i, 0 ≤ α i) (ha₁ : ∑ i, α i ≤ 1)
    (he : ∀ i, ∑ ω, w ω * (E i ω)^2 ≤ 16 * b i) :
    ∑ ω, w ω * objective α b E ω ≤ 1 := by
  unfold objective
  simp_rw [mul_sum]
  rw [sum_comm]
  refine le_trans (sum_le_sum ?_) ha₁
  intro i _
  rcases (hb i).eq_or_lt with hz | hp
  · simpa [← hz] using ha i
  calc
    _ = α i * (∑ ω, w ω * (E i ω)^2) / (16 * b i) := by
      simp_rw [div_eq_mul_inv]
      rw [mul_sum, sum_mul]
      exact sum_congr rfl fun ω _ => by ring
    _ ≤ _ := (div_le_iff₀ (by positivity : 0 < 16 * b i)).mpr
      (mul_le_mul_of_nonneg_left (he i) (ha i))

theorem exists_minimum (hw : ∀ ω, 0 ≤ w ω) (hw₁ : ∑ ω, w ω = 1)
    (F : Ω → ℝ) : ∃ ω, 0 < w ω ∧ ∀ η, 0 < w η → F ω ≤ F η := by
  have hs : (univ.filter fun ω => 0 < w ω).Nonempty := by
    obtain ⟨ω,hω,hne⟩ := exists_ne_zero_of_sum_ne_zero (hw₁.trans_ne one_ne_zero)
    exact ⟨ω,mem_filter.mpr ⟨hω,lt_of_le_of_ne (hw ω) (Ne.symm hne)⟩⟩
  obtain ⟨ω,hω,hmin⟩ := exists_min_image _ F hs
  exact ⟨ω,(mem_filter.mp hω).2,fun η hη => hmin η (mem_filter.mpr ⟨mem_univ η,hη⟩)⟩

/-- Every minimizer on the positive support obeys the simultaneous
inequalities, regardless of tie breaking. -/
theorem bounds_of_minimum (hw : ∀ ω, 0 ≤ w ω) (hw₁ : ∑ ω, w ω = 1)
    (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ α i) (ha₁ : ∑ i, α i ≤ 1)
    (he : ∀ i, ∑ ω, w ω * (E i ω)^2 ≤ 16 * b i)
    {ω : Ω} (hp : 0 < w ω)
    (hmin : ∀ η, 0 < w η → objective α b E ω ≤ objective α b E η) :
    ∀ i, α i * (E i ω)^2 ≤ 16 * b i := by
  obtain ⟨η,hη,hs⟩ := support hw hw₁ _ (objective_mean_le hb ha ha₁ he)
  have hlow := (hmin η hη).trans hs
  intro i
  rcases (hb i).eq_or_lt with hz | hi
  · have hterm : w ω * (E i ω)^2 ≤ 16 * b i :=
      (single_le_sum (f := fun j => w j * (E i j)^2)
        (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (mem_univ ω)).trans (he i)
    rw [← hz, mul_zero] at hterm ⊢
    have hzero := nonpos_of_mul_nonpos_right hterm hp
    exact mul_nonpos_of_nonneg_of_nonpos (ha i) hzero
  have hsum : α i * (E i ω)^2 / (16 * b i) ≤ 1 :=
    (single_le_sum (f := fun k => α k * (E k ω)^2 / (16 * b k))
      (fun k _ => div_nonneg (mul_nonneg (ha k) (sq_nonneg _))
        (mul_nonneg (by norm_num) (hb k))) (mem_univ i)).trans hlow
  rwa [div_le_iff₀ (by positivity : 0 < 16 * b i), one_mul] at hsum

def prefixObjective (K : ℕ) (p : ℝ) (E : ℕ → Ω → ℝ) : Ω → ℝ :=
  objective (fun i : Fin (K+1) => budget (K-i.val))
    (fun i => mass i.val / p) (fun i => E i.val)

/-- A deterministic choice by minimizing the prefix objective has the
same guarantees as the existential selector. -/
theorem primes_of_minimum {E : ℕ → Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hw₁ : ∑ ω, w ω = 1)
    (hp : 0 < p) (hK : 1 ≤ p * mass K)
    (he : ∀ m ≤ K, ∑ ω, w ω * (E m ω)^2 ≤ 16 * (mass m / p))
    {ω : Ω} (hω : 0 < w ω)
    (hmin : ∀ η, 0 < w η → prefixObjective K p E ω ≤ prefixObjective K p E η) :
    ∀ m ≤ K,
      |E m ω| ≤ 6 * (((K-m : ℕ) : ℝ)+1) * Real.sqrt (mass m / p) ∧
      |E m ω| / mass m ≤ 12 / Real.sqrt (Real.sqrt (p * mass m)) := by
  have ha (m : ℕ) : 0 < mass m := ThreeBudget.a_pos oddPrime_ge m
  have hb (m : ℕ) : 0 ≤ mass m / p := (div_pos (ha m) hp).le
  have h := bounds_of_minimum (α := fun i : Fin (K+1) => budget (K-i.val))
    (b := fun i => mass i.val / p) (E := fun i => E i.val) hw hw₁
    (fun i => hb i.val) (fun i => by unfold budget; positivity) (prefix_budget K)
    (fun i => he i.val (Nat.le_of_lt_succ i.isLt)) hω hmin
  intro m hm
  have h1 := remove_budget (d := K-m) (E := E m ω) (hb m) (h ⟨m,Nat.lt_succ_of_le hm⟩)
  refine ⟨h1, (div_le_div_of_nonneg_right h1 (ha m).le).trans ?_⟩
  have h2 := prefix_relative hp (ThreeBudget.step oddPrime_ge) hK hm
  rw [mul_assoc, mul_div_assoc]
  convert mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 6) using 1
  ring

end

end GrossCrossings.Directional.ThreePrefix
