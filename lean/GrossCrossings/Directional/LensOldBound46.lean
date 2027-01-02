import GrossCrossings.Directional.LensCarry31
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Finset.Max

/-!
# Comparing every candidate in Minowa's Theorem 1.1

This is an arithmetic comparison with the expressions on page 2 of
Yuki Minowa, arXiv:2612.15373v1. The theorem allows *any* nonnegative
integer u, including the least u used there. It does not assume the
existence of an axial map or assert an inequality about TC.
-/

namespace GrossCrossings.Directional.LensOldBound46

def val (p k : ℕ) : ℕ := padicValNat p ((2*k).choose k)

def delta (p u : ℕ) : ℕ :=
  if (u+1) % (p-1) = 0 ∧ ((u+1) / (p-1)) % (p-2) = 0 then 1 else 0

def alpha (p r u : ℕ) : ℕ :=
  if r = 0 then 0 else
    (p-1)*r + (u+1)/(p-1) + (u+1)/((p-1)*(p-2)) - delta p u

def beta (p r u : ℕ) : ℕ :=
  if r = 0 then 0 else (alpha p r u - (p-1)*r + 2)*(p-2) - u

def admissible (p Q k u : ℕ) : Prop :=
  k + alpha p (val p k) u + beta p (val p k) u < Q

def score (p k u : ℕ) : ℤ :=
  let a := alpha p (val p k) u
  let b := beta p (val p k) u
  (↑(4*k) : ℤ) - ↑(2*(p-1)*a) + 2*((↑b : ℤ) - ↑(b/p)) + 1

/-- Both subtractions defining the positive-valuation branch are exact.
We use the two remainders in the successive divisions of u+1. -/
theorem parameters {p r : ℕ} (hp : 3 ≤ p) (hr : 0 < r) (u : ℕ) :
    alpha p r u + delta p u =
      (p-1)*r + (u+1)/(p-1) + (u+1)/((p-1)*(p-2)) ∧
    (p-1)*r ≤ alpha p r u ∧
    beta p r u + u = (alpha p r u - (p-1)*r + 2)*(p-2) ∧
    2 ≤ beta p r u ∧ beta p r u ≤ 2*(p-2) := by
  let q := (u+1)/(p-1)
  have hm : (u+1) % (p-1) < p-1 := Nat.mod_lt _ (by omega)
  have hn : q % (p-2) < p-2 := Nat.mod_lt _ (by omega)
  have hu : (u+1) % (p-1) + q*(p-1) = u+1 := Nat.mod_add_div' _ _
  have hv : q % (p-2) + q/(p-2)*(p-2) = q := Nat.mod_add_div' _ _
  have hq : q*(p-1) = q*(p-2) + q := by
    rw [← Nat.mul_succ, show (p-2).succ = p-1 by omega]
  have hd : delta p u ≤ q := by
    unfold delta
    split
    · rename_i h
      by_contra! hz
      have : q = 0 := by omega
      rw [h.1, this, zero_mul] at hu
      omega
    · exact Nat.zero_le _
  have hq₀ := Nat.zero_le (q/(p-2))
  have ha : alpha p r u + delta p u = (p-1)*r + q + q/(p-2) := by
    unfold alpha
    rw [if_neg hr.ne', ← Nat.div_div_eq_div_mul]
    change (p-1)*r + q + q/(p-2) - delta p u + delta p u = _
    omega
  have ht : alpha p r u - (p-1)*r + 2 + delta p u = q + q/(p-2) + 2 := by omega
  have hmul := congrArg (· * (p-2)) ht
  change (alpha p r u - (p-1)*r + 2 + delta p u) * (p-2) = (q + q/(p-2) + 2) * (p-2) at hmul
  rw [Nat.add_mul _ (delta p u), Nat.add_mul (q+q/(p-2)) 2, Nat.add_mul q] at hmul
  have hrem : 1 ≤ delta p u * (p-2) + (u+1) % (p-1) + q % (p-2) ∧
      delta p u * (p-2) + (u+1) % (p-1) + q % (p-2) ≤ 2*(p-2)-1 := by
    unfold delta
    change 1 ≤ (if (u+1) % (p-1) = 0 ∧ q % (p-2) = 0 then 1 else 0) * (p-2) + _ + _ ∧ _
    split
    · rename_i h
      simp only [one_mul, h.1, h.2, add_zero]
      omega
    · simp only [zero_mul, zero_add]
      omega
  rw [← Nat.div_div_eq_div_mul]
  refine ⟨ha, by omega, ?_⟩
  unfold beta
  rw [if_neg hr.ne']
  omega

/-- If twice the deficit is at most p^n, there is a carry through
every modulus p^n, ..., p^A in doubling k. -/
theorem carry {p n A k : ℕ} (hp : p.Prime) (hn : n ≤ A)
    (hk : k < p^A) (hx : 2*(p^A-k) ≤ p^n) :
    A+1-n ≤ val p k := by
  let j := 2*(p^A-k)-1
  have hj : 0 < j := by unfold j; omega
  have hjn : j < p^n := by unfold j; omega
  have hjQ := hjn.trans_le (Nat.pow_le_pow_right hp.pos hn)
  have hlog := Nat.log_lt_of_lt_pow hj.ne' hjn
  have hd := LensCarry31.carry_dvd hp hj hjQ hk hk (by unfold j; omega)
  rw [hp.pow_dvd_iff_le_factorization (Nat.choose_pos (Nat.le_add_right k k)).ne'] at hd
  unfold val
  rw [two_mul, ← Nat.factorization_def _ hp]
  omega

theorem costs {p r : ℕ} (hp : 3 ≤ p) (u : ℕ) :
    (p-1)*r ≤ alpha p r u ∧ beta p r u ≤ (p-1)*alpha p r u := by
  by_cases hz : r = 0
  · simp [alpha, beta, hz]
  obtain ⟨_, ha, _, _, hb⟩ := parameters hp (Nat.pos_of_ne_zero hz) u
  have hw : p-1 ≤ (p-1)*r := Nat.le_mul_of_pos_right _ (by omega)
  have h₂ := Nat.mul_le_mul_left (p-1) (show 2 ≤ alpha p r u by omega)
  rw [Nat.mul_two] at h₂
  exact ⟨ha, by omega⟩

/-- Arithmetic core of the comparison, with explicit hypotheses on the
valuation and costs. The separate proof using Kummer supplies both carries. -/
theorem strict {p h H s Q k u : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hh : 2 ≤ h)
    (hH : H = p^(h-1)) (h3 : 3 < H) (hs : (p-1)*s+1 = H)
    (hQ : Q = p^(s+h)) (hadm : admissible p Q k u) :
    score p k u < (↑(4*Q) : ℤ) - ↑(2*(p+1)*H) := by
  let a := alpha p (val p k) u
  let b := beta p (val p k) u
  let x := Q-k
  change k+a+b < Q at hadm
  obtain ⟨ha, hb⟩ := costs (r := val p k) hp3 u
  change (p-1)*val p k ≤ a at ha
  change b ≤ (p-1)*a at hb
  have hx : a+b+1 ≤ x := by unfold x; omega
  have hpH : p^h = p*H := by
    rw [hH, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ h)]
  have hcarry (j : ℕ) (hj : j ≤ s+h) (hxj : 2*x ≤ p^j) :
      s+h+1-j ≤ val p k := by
    unfold x at hxj
    rw [hQ] at hxj hadm
    exact carry hp hj (by omega) hxj
  have hp₁ : (p-1)*a + a = p*a := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have he : 2*x + (p-1)*a > b + (p+1)*H := by
    by_contra! hsmall
    rw [Nat.succ_mul p H] at hsmall
    have h₁ : x+p*a+1 ≤ p*H+H := by omega
    have hpH₂ := Nat.mul_le_mul_right H hp3
    have h₂ : 2*x ≤ p^(h+1) := by
      rw [pow_succ, hpH]
      have hmul := Nat.mul_le_mul_left (p*H) hp3
      omega
    have hs₀ : 1 ≤ s := Nat.pos_of_ne_zero (by
      intro hz
      rw [hz, mul_zero] at hs
      omega)
    have h₃ : s ≤ val p k := by
      have := hcarry (h+1) (by omega) h₂
      omega
    have ha₁ : H ≤ a+1 := by
      have := Nat.mul_le_mul_left (p-1) h₃
      omega
    have h₄ := Nat.mul_le_mul_left p ha₁
    rw [Nat.mul_succ] at h₄
    have h₅ : 2*x ≤ p^h := by
      rw [hpH]
      have h₆ : 2*(H+p-1) ≤ p*H := by
        have h₇ := Nat.mul_le_mul_left (p-3) (show 4 ≤ H by omega)
        rw [Nat.sub_mul, Nat.sub_mul] at h₇
        omega
      omega
    have h₈ : s+1 ≤ val p k := by
      have := hcarry h (by omega) h₅
      omega
    have ha₂ : H ≤ a := by
      have h₉ := Nat.mul_le_mul_left (p-1) h₈
      rw [Nat.mul_succ] at h₉
      omega
    have h₁₀ := Nat.mul_le_mul_left p ha₂
    omega
  change (↑(4*k) : ℤ) - ↑(2*(p-1)*a) + 2*((↑b : ℤ) - ↑(b/p)) + 1 < _
  rw [Nat.mul_assoc 2 (p-1) a, Nat.mul_assoc 2 (p+1) H]
  have hdiv := Nat.zero_le (b/p)
  unfold x at he
  omega

open Finset

/-- The envelope at m = Q−1, allowing *all* k in [0,Q). We include
even k below p−1, so this is at least the original optimized value
for the same selection of u. -/
def candidates (p Q : ℕ) (u : ℕ → ℕ) : Finset ℤ :=
  ((range Q).filter (fun k => k + alpha p (val p k) (u k) +
    beta p (val p k) (u k) < Q)).image fun k => score p k (u k)

theorem nonempty {p Q : ℕ} (hQ : 0 < Q) (u : ℕ → ℕ) :
    (candidates p Q u).Nonempty := by
  refine ⟨score p 0 (u 0), mem_image.mpr ⟨0, mem_filter.mpr ⟨mem_range.mpr hQ, ?_⟩, rfl⟩⟩
  simp [val, alpha, beta, hQ]

theorem max_strict {p h H s Q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hh : 2 ≤ h)
    (hH : H = p^(h-1)) (h3 : 3 < H) (hs : (p-1)*s+1 = H)
    (hQ : Q = p^(s+h)) (u : ℕ → ℕ) :
    (candidates p Q u).max' (nonempty (hQ.symm ▸ Nat.pow_pos hp.pos) u) <
      (↑(4*Q) : ℤ) - ↑(2*(p+1)*H) := by
  have hm := (candidates p Q u).max'_mem (nonempty (hQ.symm ▸ Nat.pow_pos hp.pos) u)
  obtain ⟨k, hk, he⟩ := mem_image.mp hm
  rw [← he]
  exact strict hp hp3 hh hH h3 hs hQ (mem_filter.mp hk).2

#print axioms parameters
#print axioms carry
#print axioms strict
#print axioms max_strict

end GrossCrossings.Directional.LensOldBound46
