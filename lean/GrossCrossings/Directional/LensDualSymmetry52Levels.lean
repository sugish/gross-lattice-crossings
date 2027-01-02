import GrossCrossings.Directional.LensDualSymmetry52
import GrossCrossings.Directional.LensDirect46LevelSpan
import GrossCrossings.Directional.LensDual46Reverse
import Mathlib.FieldTheory.Finite.Basic

/-! # Symmetry of the full weighted test

Every integer matrix preserves membership in the relation lattice.
If the determinant is a unit at p, the converse holds as well. This
is a result about the finite presentation alone.
-/

noncomputable section

namespace GrossCrossings.Directional.LensDualSymmetry52.Change

open Polynomial Finset LensDirect46 LensDual46

variable {p d k j : ℕ}

private def Z (p : ℕ) : ℤ[X] := D p ^ (p-1)

private theorem width_eq (_hp : 1 < p) : (p+1)*(p-1) = p^2-1 := by
  rw [Nat.mul_sub, Nat.succ_mul, pow_two, Nat.mul_one]
  omega

private theorem D_le (p : ℕ) : (D p).natDegree ≤ p+1 := by
  refine (natDegree_sub_le _ _).trans ?_
  rw [natDegree_X, natDegree_X_pow]
  omega

private theorem Z_le (hp : 1 < p) : (Z p).natDegree ≤ p^2-1 :=
  (degree_pow (D_le p) (p-1)).trans (width_eq hp).le

variable (g : Change)

theorem pull_D (p : ℕ) :
    g.pull (p+1) (D p) = g.A*g.B^p - g.A^p*g.B := by
  rw [pull, D, homogenize_sub, homogenize_X (by omega),
    homogenize_X_pow (Nat.le_succ p), Nat.add_sub_cancel,
    show p+1-p = 1 by omega, pow_one, map_sub, map_mul, map_mul,
    map_pow, map_pow]
  simp only [MvPolynomial.eval₂Hom_X']
  rfl

theorem pull_D_mod (hp : p.Prime) :
    Polynomial.map (Int.castRingHom (ZMod p)) (g.pull (p+1) (D p)) =
    Polynomial.map (Int.castRingHom (ZMod p)) (C g.det * D p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let σ := Int.castRingHom (ZMod p)
  have hc (a : ℤ) : (C (σ a) : (ZMod p)[X]) ^ p = C (σ a) := by rw [← map_pow, ZMod.pow_card]
  have hf (a b : ℤ) :
      (C (σ a) * X + C (σ b) : (ZMod p)[X])^p = C (σ a) * X^p + C (σ b) := by
    rw [add_pow_char _ _ p, mul_pow, hc, hc]
  change Polynomial.map σ (g.pull (p+1) (D p)) = Polynomial.map σ (C g.det * D p)
  rw [pull_D]
  simp only [A, B, D, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_add, map_X, map_C, hf]
  simp only [det, map_sub, map_mul]
  ring

private theorem scaled (hp : p.Prime) :
    ∃ E : ℤ[X], E.natDegree ≤ p^2-1 ∧
      (g.pull (p+1) (D p))^(p-1) = C (g.det^(p-1)) * Z p + C (p:ℤ) * E := by
  have hm : Polynomial.map (Int.castRingHom (ZMod p))
      ((g.pull (p+1) (D p))^(p-1) - C (g.det^(p-1)) * Z p) = 0 := by
    rw [Z, map_pow, ← mul_pow, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_pow, pull_D_mod g hp, sub_self]
  have hdvd : C (p:ℤ) ∣ (g.pull (p+1) (D p))^(p-1) - C (g.det^(p-1)) * Z p := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := congrArg (fun P : (ZMod p)[X] => P.coeff i) hm
    rw [coeff_map, coeff_zero] at h
    exact h
  obtain ⟨E,hE⟩ := hdvd
  refine ⟨E,?_,by rw [← hE]; ring⟩
  have hdeg := natDegree_sub_le ((g.pull (p+1) (D p))^(p-1)) (C (g.det^(p-1)) * Z p)
  rw [hE, natDegree_C_mul (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)] at hdeg
  refine hdeg.trans (max_le ?_ ((natDegree_C_mul_le _ _).trans (Z_le hp.one_lt)))
  have ha : (g.A^p).natDegree ≤ p := by simpa only [one_mul] using degree_pow g.A_le p
  have hb : (g.B^p).natDegree ≤ p := by simpa only [one_mul] using degree_pow g.B_le p
  have hbase : (g.pull (p+1) (D p)).natDegree ≤ p+1 := by
    rw [pull_D]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans ((Nat.add_le_add g.A_le hb).trans (Nat.add_comm 1 p).le)
    · exact natDegree_mul_le.trans (Nat.add_le_add ha g.B_le)
  exact (degree_pow hbase _).trans (width_eq hp.one_lt).le

private theorem levels_poly {f : Vec d} (h : levels p f) (P : ℤ[X])
    (hd : (p^2-1)*k+P.natDegree ≤ d) :
    (p:ℤ)^(k+1) ∣ pairing f ((Z p)^k * P) := by
  rw [P.as_sum_range_C_mul_X_pow, Finset.mul_sum, map_sum]
  apply dvd_sum
  intro j hj
  have hj' := mem_range.mp hj
  rw [mul_left_comm, C_mul', map_smul, smul_eq_mul, Z, ← pow_mul]
  exact dvd_mul_of_dvd_right (h k j (by omega)) _

private theorem levels_scaled {f : Vec d} (hp : p.Prime) (h : levels p f) (P : ℤ[X])
    (hd : (p^2-1)*k+P.natDegree ≤ d) :
    (p:ℤ)^(k+1) ∣ pairing f (((g.pull (p+1) (D p))^(p-1))^k * P) := by
  obtain ⟨E,hE,hcomp⟩ := g.scaled hp
  rw [hcomp, add_pow, Finset.sum_mul, map_sum]
  apply dvd_sum
  intro l hl
  have hl' := Nat.le_of_lt_succ (mem_range.mp hl)
  have hdeg : (p^2-1)*l+(E^(k-l)*P).natDegree ≤ d := by
    have h1 := degree_pow hE (k-l)
    have h3 := natDegree_mul_le.trans (Nat.add_le_add h1 (le_refl P.natDegree))
    rw [Nat.mul_sub] at h3
    have h4 := Nat.mul_le_mul_left (p^2-1) hl'
    omega
  have hh := levels_poly h _ hdeg
  have hpow : (p:ℤ)^(k+1) ∣ (p:ℤ)^(k-l) * pairing f ((Z p)^l * (E^(k-l)*P)) := by
    have hx := mul_dvd_mul_left ((p:ℤ)^(k-l)) hh
    rw [← pow_add,show k-l+(l+1) = k+1 by omega] at hx
    exact hx
  rw [show (C (g.det^(p-1)) * Z p)^l * (C (p:ℤ)*E)^(k-l) * (k.choose l:ℤ[X]) * P =
      C ((k.choose l:ℤ) * (g.det^(p-1))^l) *
        (C ((p:ℤ)^(k-l)) * ((Z p)^l * (E^(k-l)*P))) by
        simp only [map_natCast,map_mul,map_pow,mul_pow]
        ring,
    C_mul', C_mul',map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact dvd_mul_of_dvd_right hpow _

/-- Forward preservation holds even for singular integer matrices. -/
theorem levels_act (hp : p.Prime) {f : Vec d} (h : levels p f) :
    levels p (g.act f) := by
  intro k j hd
  have hw : (p+1)*((p-1)*k) = (p^2-1)*k := by rw [← Nat.mul_assoc,width_eq hp.one_lt]
  have ha : (D p ^ ((p-1)*k)).natDegree ≤ (p^2-1)*k :=
    (degree_pow (D_le p) _).trans hw.le
  have hb : (X^j : ℤ[X]).natDegree ≤ d-(p^2-1)*k := by rw [natDegree_X_pow]; omega
  have hd' : (p^2-1)*k+(d-(p^2-1)*k) = d := by omega
  have he := g.pull_mul ha hb
  rw [hd'] at he
  have ht := g.pull_pow (D_le p) ((p-1)*k)
  rw [hw, pow_mul (g.pull _ _)] at ht
  rw [pairing_act g f _ (natDegree_mul_le.trans ((Nat.add_le_add ha hb).trans hd'.le)),
    he, ht, pull_X_pow g (by omega)]
  apply levels_scaled g hp h
  have hx : (g.A^j).natDegree ≤ j := by simpa only [one_mul] using degree_pow g.A_le j
  have hy : (g.B^(d-(p^2-1)*k-j)).natDegree ≤ d-(p^2-1)*k-j := by
    simpa only [one_mul] using degree_pow g.B_le (d-(p^2-1)*k-j)
  have hz := natDegree_mul_le.trans (Nat.add_le_add hx hy)
  omega

/-- Every integral change invertible modulo p preserves and reflects the test. -/
theorem detected_act_iff (hp : p.Prime) (hu : ¬ (p:ℤ) ∣ g.det) (f : Vec d) :
    detected hp (g.act f) ↔ detected hp f := by
  rw [detected,detected,local_iff_integral hp,local_iff_integral hp]
  apply not_congr
  constructor
  · intro hg
    have h := g.adj.levels_act hp ((span_iff_levels hp.one_lt _).mp hg)
    rw [adj_act, ← span_iff_levels hp.one_lt] at h
    exact (saturated hp f (g.det^d) (fun hd =>
      hu ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd))).mp h
  · rw [span_iff_levels hp.one_lt, span_iff_levels hp.one_lt]
    exact g.levels_act hp

#print axioms pull_D_mod
#print axioms levels_act
#print axioms detected_act_iff

end GrossCrossings.Directional.LensDualSymmetry52.Change
