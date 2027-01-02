import GrossCrossings.Directional.LensDirect46Pair
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.FieldTheory.Finite.Basic

/-! # Translation invariance of the weighted polynomial test

On dehomogenizing at x=1, the binary form x^p y - x y^p becomes
D = X - X^p. Its translate agrees with D modulo p. Consequently
each lost factor of D^(p-1) in the expansion of a translate buys
a factor p, without exceeding the degree cutoff.
-/

namespace GrossCrossings.Directional.LensDirect46

open Polynomial LensDual46 Finset

variable {p d k j : ℕ}

noncomputable section

private def Z (p : ℕ) : ℤ[X] := D p ^ (p-1)

private theorem Z_degree (hp : 1 < p) : (Z p).natDegree ≤ p^2-1 := by
  have hD : (D p).natDegree ≤ p := by
    apply le_trans (natDegree_sub_le _ _)
    rw [natDegree_X, natDegree_X_pow]
    omega
  apply le_trans natDegree_pow_le
  apply le_trans (Nat.mul_le_mul_left _ hD)
  rw [Nat.sub_mul, pow_two, one_mul]
  omega

private theorem translated (hp : p.Prime) (b : ℤ) :
    ∃ E : ℤ[X], E.natDegree ≤ p^2-1 ∧
      (Z p).comp (X+C b) = Z p + C (p:ℤ) * E := by
  let _ : Fact p.Prime := ⟨hp⟩
  let σ := Int.castRingHom (ZMod p)
  have hmap : Polynomial.map σ ((Z p).comp (X+C b) - Z p) = 0 := by
    rw [Z, pow_comp, D, sub_comp, X_comp, X_pow_comp]
    have hconst : (C (σ b) : (ZMod p)[X]) ^ p = C (σ b) := by rw [← map_pow, ZMod.pow_card]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add,
      map_X, map_C, add_pow_char (X : (ZMod p)[X]) (C (σ b)) p,
      hconst]
    ring
  have hdvd : C (p:ℤ) ∣ (Z p).comp (X+C b) - Z p := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := congrArg (fun P : (ZMod p)[X] => P.coeff i) hmap
    rw [coeff_map, coeff_zero] at h
    exact h
  obtain ⟨E,hE⟩ := hdvd
  refine ⟨E,?_,by rw [← hE]; ring⟩
  have hdeg := natDegree_sub_le ((Z p).comp (X+C b)) (Z p)
  rw [hE, natDegree_C_mul (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0),
    natDegree_comp, natDegree_X_add_C, mul_one, max_self] at hdeg
  exact hdeg.trans (Z_degree hp.one_lt)

private theorem levels_mul {f : Vec d} (h : levels p f) (P : ℤ[X])
    (hd : (p^2-1)*k+P.natDegree ≤ d) :
    (p:ℤ)^(k+1) ∣ pairing f ((Z p)^k * P) := by
  rw [P.as_sum_range_C_mul_X_pow, Finset.mul_sum, map_sum]
  apply dvd_sum
  intro j hj
  have hj' := mem_range.mp hj
  rw [mul_left_comm, C_mul', map_smul, smul_eq_mul, Z, ← pow_mul]
  exact dvd_mul_of_dvd_right (h k j (by omega)) _

private theorem levels_translated {f : Vec d} (hp : p.Prime) (h : levels p f) (b : ℤ)
    (hd : (p^2-1)*k+j ≤ d) :
    (p:ℤ)^(k+1) ∣ pairing f ((D p ^ ((p-1)*k) * X^j).comp (X+C b)) := by
  obtain ⟨E,hE,hcomp⟩ := translated hp b
  rw [pow_mul, mul_comp, pow_comp, X_pow_comp]
  change (p:ℤ)^(k+1) ∣ pairing f (((Z p).comp (X+C b))^k * (X+C b)^j)
  rw [hcomp, add_pow, Finset.sum_mul, map_sum]
  apply dvd_sum
  intro l hl
  have hl' := Nat.le_of_lt_succ (mem_range.mp hl)
  have hdeg : (p^2-1)*l+(E^(k-l)*(X+C b)^j).natDegree ≤ d := by
    have h1 : (E^(k-l)).natDegree ≤ (k-l)*(p^2-1) :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left _ hE)
    have h2 : ((X+C b)^j).natDegree ≤ j := by
      apply le_trans natDegree_pow_le
      rw [natDegree_X_add_C,mul_one]
    have h3 := natDegree_mul_le.trans (Nat.add_le_add h1 h2)
    rw [Nat.mul_comm (k-l), Nat.mul_sub] at h3
    have h4 := Nat.mul_le_mul_left (p^2-1) hl'
    omega
  have hh := levels_mul h _ hdeg
  have hpow : (p:ℤ)^(k+1) ∣ (p:ℤ)^(k-l) * pairing f ((Z p)^l * (E^(k-l)*(X+C b)^j)) := by
    have hx := mul_dvd_mul_left ((p:ℤ)^(k-l)) hh
    rw [← pow_add,show k-l+(l+1) = k+1 by omega] at hx
    exact hx
  rw [show (Z p)^l * (C (p:ℤ)*E)^(k-l) * (k.choose l:ℤ[X]) * (X+C b)^j =
      C (k.choose l:ℤ) * (C ((p:ℤ)^(k-l)) * ((Z p)^l * (E^(k-l)*(X+C b)^j))) by
        simp only [map_natCast,map_pow,mul_pow]
        ring,
    C_mul', C_mul',map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact dvd_mul_of_dvd_right hpow _

/-- Translation of test polynomials preserves and reflects all levels. -/
theorem levels_translate_iff (hp : p.Prime) (b : ℤ) {f g : Vec d}
    (hfg : ∀ P : ℤ[X], P.natDegree ≤ d → pairing g P = pairing f (P.comp (X+C b))) :
    levels p g ↔ levels p f := by
  have imp (a : ℤ) (x y : Vec d)
      (hxy : ∀ P : ℤ[X], P.natDegree ≤ d → pairing y P = pairing x (P.comp (X+C a))) :
      levels p x → levels p y := by
    intro h k j hd
    rw [hxy]
    · exact levels_translated hp h a hd
    · have hk := (natDegree_pow_le (p := Z p) (n := k)).trans
        (Nat.mul_le_mul_left _ (Z_degree hp.one_lt))
      rw [pow_mul]
      apply le_trans natDegree_mul_le
      rw [natDegree_X_pow]
      rw [Nat.mul_comm (p^2-1)] at hd
      exact (Nat.add_le_add_right hk _).trans hd
  refine ⟨imp (-b) g f ?_,imp b f g hfg⟩
  intro P hP
  rw [hfg]
  · rw [comp_assoc,add_comp,X_comp,C_comp,map_neg,add_neg_cancel_right,comp_X]
  · rwa [natDegree_comp,natDegree_X_add_C,mul_one]

#print axioms levels_translate_iff

end

end GrossCrossings.Directional.LensDirect46
