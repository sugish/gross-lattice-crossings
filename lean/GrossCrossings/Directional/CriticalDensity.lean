import GrossCrossings.Directional.PartnerThreshold
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical width: finite Euler factors and partner masses

The variables in this file are normalized. A minor E carries the block mass
m E = m_E / T. The local factor is the actual Euler totient ratio.
-/

namespace GrossCrossings.Directional.CriticalDensity
open Finset
noncomputable section

/-- A product over finitely many primes. -/
def factor (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - 1 / (p : ℝ))

/-- All distinct prime factors, including for nonsquarefree determinants. -/
def rho (D : ℕ) : ℝ := factor D.primeFactors

/-- Reciprocal-prime tail after removing the finite set P. -/
def tail (P : Finset ℕ) (D : ℕ) : ℝ :=
  ∑ p ∈ D.primeFactors \ P, 1 / (p : ℝ)

theorem factor_pos {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    0 < factor P := by
  apply prod_pos
  intro p h
  have h1 : (1 : ℝ) < p := by exact_mod_cast (hp p h).one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < p)).mpr h1)

theorem factor_le_one {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    factor P ≤ 1 := by
  apply prod_le_one
  · intro p h
    have h1 : (1 : ℝ) < p := by exact_mod_cast (hp p h).one_lt
    exact sub_nonneg.mpr ((div_le_one (by linarith : (0 : ℝ) < p)).mpr h1.le)
  · intro p _
    exact sub_le_self _ (by positivity)

theorem rho_pos (D : ℕ) : 0 < rho D :=
  factor_pos fun _ h => Nat.prime_of_mem_primeFactors h

theorem rho_le_one (D : ℕ) : rho D ≤ 1 :=
  factor_le_one fun _ h => Nat.prime_of_mem_primeFactors h

theorem rho_eq_totient {D : ℕ} (hd : D ≠ 0) : rho D = (D.totient : ℝ) / D := by
  have he : (D.totient : ℝ) * (∏ p ∈ D.primeFactors, (p : ℝ)) =
      D * ∏ p ∈ D.primeFactors, ((p : ℝ) - 1) := by
    have aux := congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors D)
    simp only [Nat.cast_mul, Nat.cast_prod] at aux
    rw [aux]
    congr 1
    apply prod_congr rfl
    intro p h
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors h).one_lt.le, Nat.cast_one]
  have hn : (∏ p ∈ D.primeFactors, (p : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p h => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors h).ne_zero
  calc
    rho D = ∏ p ∈ D.primeFactors, (((p : ℝ) - 1) / p) := by
      unfold rho factor
      apply prod_congr rfl
      intro p h
      rw [sub_div, div_self (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors h).ne_zero)]
    _ = _ := by
      rw [Finset.prod_div_distrib, div_eq_div_iff hn (Nat.cast_ne_zero.mpr hd), he, mul_comm]

theorem factor_lower (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    1 - (∑ p ∈ P, 1 / (p : ℝ)) ≤ factor P := by
  induction P using Finset.induction_on with
  | empty => simp [factor]
  | @insert p P h ih =>
    have hr : ∀ q ∈ P, Nat.Prime q := fun _ hq => hp _ (mem_insert_of_mem hq)
    have hu := factor_le_one hr
    have hi := ih hr
    rw [sum_insert h, factor, prod_insert h]
    change _ ≤ (1 - 1 / (p : ℝ)) * factor P
    linarith only [hi, mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1 / (p : ℝ))]

theorem tail_nonneg (P : Finset ℕ) (D : ℕ) : 0 ≤ tail P D :=
  sum_nonneg fun _ _ => by positivity

/-- The product over a superset can only decrease the source density. -/
theorem rho_lower {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (D : ℕ) :
    factor P * (1 - tail P D) ≤ rho D := by
  have hh : ∀ p ∈ D.primeFactors \ P, Nat.Prime p := fun _ h =>
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1
  calc
    _ ≤ factor P * factor (D.primeFactors \ P) :=
      mul_le_mul_of_nonneg_left (factor_lower _ hh) (factor_pos hp).le
    _ = factor (P ∪ D.primeFactors) := by
      unfold factor
      rw [← prod_union (disjoint_sdiff_self_right.mono_left (Subset.refl _)), union_sdiff_self_eq_union]
    _ = factor D.primeFactors * factor (P \ D.primeFactors) := by
      unfold factor
      rw [← prod_union (disjoint_sdiff_self_right.mono_left (Subset.refl _)), union_sdiff_self_eq_union,
        union_comm]
    _ ≤ rho D := mul_le_of_le_one_right (rho_pos _).le
      (factor_le_one fun _ h => hp _ (mem_sdiff.mp h).1)

/-- Weighted block mass with no forbidden small prime. -/
def freeMass (s P : Finset ℕ) (m : ℕ → ℝ) : ℝ :=
  ∑ E ∈ s with Disjoint E.primeFactors P, m E

/-- Euler-weighted mass of admissible partners, before the width factor. -/
def partners (s : Finset ℕ) (m : ℕ → ℝ) (D : ℕ) : ℝ :=
  ∑ E ∈ s with D.Coprime E, m E * rho E

def badMass (s P : Finset ℕ) (m : ℕ → ℝ) : ℝ :=
  ∑ E ∈ s, m E * tail P E

def divisibleMass (s : Finset ℕ) (m : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ E ∈ s with p ∣ E, m E

variable {s P : Finset ℕ} {m : ℕ → ℝ} {D : ℕ}

theorem partners_nonneg (hm : ∀ E ∈ s, 0 ≤ m E) (D : ℕ) :
    0 ≤ partners s m D := sum_nonneg fun E h =>
  mul_nonneg (hm _ (mem_filter.mp h).1) (rho_pos E).le

theorem partners_total (hm : ∀ E ∈ s, 0 ≤ m E) (D : ℕ) :
    partners s m D ≤ ∑ E ∈ s, m E := by
  unfold partners
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun E h _ => hm E h))
  intro E h
  exact mul_le_of_le_one_right (hm _ (mem_filter.mp h).1) (rho_le_one E)

/-- The upper bound for all sources divisible by each prescribed prime. -/
theorem partners_upper (hm : ∀ E ∈ s, 0 ≤ m E) (hd : P ⊆ D.primeFactors) :
    partners s m D ≤ freeMass s P m := by
  unfold partners freeMass
  refine (sum_le_sum (g := m) ?_).trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro E h
    exact mul_le_of_le_one_right (hm _ (mem_filter.mp h).1) (rho_le_one E)
  · intro E h
    obtain ⟨he,hc⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨he,Finset.disjoint_left.mpr ?_⟩
    intro p hp hP
    exact (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (hc.of_dvd_left (Nat.dvd_of_mem_primeFactors (hd hP))) (Nat.dvd_of_mem_primeFactors hp)
  · exact fun _ h _ => hm _ (mem_filter.mp h).1

theorem rho_lower_free (h : Disjoint D.primeFactors P) : 1 - tail P D ≤ rho D := by
  unfold tail rho
  rw [Finset.sdiff_eq_self_of_disjoint h]
  exact factor_lower _ (fun _ h => Nat.prime_of_mem_primeFactors h)

/-- Pay for the common large primes by a union bound and for the loss in
the remaining totients by their reciprocal-prime tails. -/
theorem partners_lower (hs : ∀ E ∈ s, E ≠ 0) (hm : ∀ E ∈ s, 0 ≤ m E)
    (P : Finset ℕ) (hd : D ≠ 0) :
    freeMass s P m ≤ partners s m D + badMass s P m +
      ∑ p ∈ D.primeFactors \ P, divisibleMass s m p := by
  unfold freeMass partners badMass divisibleMass
  simp only [sum_filter]
  rw [sum_comm (s := D.primeFactors \ P), ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro E he
  have hmE := hm E he
  have hbad := mul_nonneg hmE (tail_nonneg P E)
  have hx : 0 ≤ (∑ p ∈ D.primeFactors \ P, if p ∣ E then m E else 0) :=
    sum_nonneg fun _ _ => by split <;> simp [hmE]
  by_cases hf : Disjoint E.primeFactors P
  · rw [if_pos hf]
    by_cases hc : D.Coprime E
    · rw [if_pos hc]
      linarith only [mul_le_mul_of_nonneg_left (rho_lower_free hf) hmE, hx]
    · rw [if_neg hc]
      obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd hc
      have hpD := hpg.trans (Nat.gcd_dvd_left D E)
      have hpE := hpg.trans (Nat.gcd_dvd_right D E)
      have hmp : p ∈ D.primeFactors \ P :=
        mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpD,hd⟩,
          disjoint_left.mp hf (Nat.mem_primeFactors.mpr ⟨hp,hpE,hs E he⟩)⟩
      refine le_add_of_nonneg_of_le (by simpa using hbad) ?_
      simpa [hpE] using single_le_sum
        (f := fun q => if q ∣ E then m E else 0)
        (fun _ _ => by split <;> simp [hmE]) hmp
  · rw [if_neg hf]
    refine add_nonneg (add_nonneg ?_ hbad) hx
    split
    · exact mul_nonneg hmE (rho_pos E).le
    · exact le_rfl

end
end GrossCrossings.Directional.CriticalDensity
