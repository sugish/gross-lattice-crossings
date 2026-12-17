import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Positivity

open Finset AddChar ZMod
open scoped ComplexConjugate

namespace GrossCrossings.Directional.CrossDual

/-!
# Full-period second moment on the product-frequency side

Characters have positive phase and Kloosterman sums have normalization
1 / √q. Indices are distinct even when their residues coincide.
-/

noncomputable section

variable {q : ℕ} [NeZero q] {ι : Type*}

def packet (J : Finset ι) (f : ι → ZMod q) (A : ι → ℂ) (n : ZMod q) : ℂ :=
  ∑ a ∈ J, A a * stdAddChar (n * f a)

private theorem orthogonal (x y : ZMod q) :
    (∑ n : ZMod q, stdAddChar (n*x) * conj (stdAddChar (n*y))) =
      if x = y then (q : ℂ) else 0 := by
  simp only [← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv,
    ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
  rw [sum_mulShift (x-y) (isPrimitive_stdAddChar q), ZMod.card]
  by_cases h : x = y <;> simp [sub_eq_zero, h]

private theorem pair_sum (J : Finset ι) (f : ι → ZMod q) (A : ι → ℂ) :
    ((∑ n : ZMod q, ‖packet J f A n‖^2 : ℝ) : ℂ) =
      (q : ℂ) * ∑ a ∈ J, ∑ b ∈ J, if f a = f b then A a * conj (A b) else 0 := by
  calc
    _ = ∑ n : ZMod q, ∑ a ∈ J, ∑ b ∈ J,
        (A a * conj (A b)) * (stdAddChar (n * f a) * conj (stdAddChar (n * f b))) := by
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [Complex.sq_norm, ← Complex.mul_conj]
      unfold packet
      rw [map_sum, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [map_mul (starRingEnd ℂ)]
      ring
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [← mul_sum, orthogonal]
      split <;> ring

/-- Exact Parseval identity when the frequencies are distinct. -/
theorem packet_parseval (J : Finset ι) (f : ι → ZMod q) (A : ι → ℂ)
    (hf : Function.Injective f) :
    (∑ n : ZMod q, ‖packet J f A n‖^2) = (q : ℝ) * ∑ a ∈ J, ‖A a‖^2 := by
  apply Complex.ofReal_injective
  rw [pair_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  rw [sum_eq_single_of_mem a ha, if_pos rfl, Complex.sq_norm, Complex.mul_conj]
  intro b _ hba
  exact if_neg fun he => hba (hf he.symm)

/-- A second use of orthogonality, now counting all ordered collisions. -/
theorem packet_collisions (J : Finset ι) (f : ι → ZMod q) :
    (∑ n : ZMod q, ‖∑ a ∈ J, stdAddChar (n * f a)‖^2) =
      (q : ℝ) * ∑ a ∈ J, ((J.filter fun b => f a = f b).card : ℝ) := by
  apply Complex.ofReal_injective
  have h := pair_sum J f (fun _ => 1)
  simpa only [packet, one_mul, map_one, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum] using h

def kl (a b : ZMod q) : ℂ :=
  (↑(Real.sqrt q) : ℂ)⁻¹ * ∑ y : (ZMod q)ˣ, stdAddChar (a * (↑(y⁻¹) : ZMod q) + b * (y : ZMod q))

/-- A unit linear coefficient can be absorbed into the inverse coefficient. -/
theorem kl_unit (a : ZMod q) (k : (ZMod q)ˣ) : kl a k = kl (a * (k : ZMod q)) 1 := by
  unfold kl
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun y => ?_
  rw [show Equiv.mulLeft k y = k*y from rfl, mul_inv, Units.val_mul, Units.val_mul, one_mul,
      ← mul_assoc, mul_assoc a, Units.mul_inv, mul_one]

theorem kl_swap (a b : ZMod q) : kl a b = kl b a := by
  unfold kl
  congr 1
  refine Fintype.sum_equiv (Equiv.inv (ZMod q)ˣ) _ _ fun y => ?_
  rw [Equiv.inv_apply, inv_inv, add_comm]

/- A partial interchange of the two coefficients. At the local factors
where e is zero, the permutation sends y to its inverse. -/
private def mix (e a b : ZMod q) : ZMod q := e*a + (1-e)*b

omit [NeZero q] in
private theorem mix_mul {e : ZMod q} (he : e*e=e) (a b x y : ZMod q) :
    mix e a b * mix e x y = mix e (a*x) (b*y) := by
  unfold mix
  linear_combination (a-b)*(x-y)*he

private def flipOn {e : ZMod q} (he : e*e=e) (y : (ZMod q)ˣ) : (ZMod q)ˣ :=
  ⟨mix e y ↑(y⁻¹), mix e ↑(y⁻¹) y,
    by rw [mix_mul he, Units.mul_inv, Units.inv_mul]; unfold mix; ring,
    by rw [mix_mul he, Units.inv_mul, Units.mul_inv]; unfold mix; ring⟩

omit [NeZero q] in
private theorem flip_twice {e : ZMod q} (he : e*e=e) (y : (ZMod q)ˣ) :
    flipOn he (flipOn he y) = y := by
  apply Units.val_injective
  change mix e (mix e y ↑(y⁻¹)) (mix e ↑(y⁻¹) y) = (y : ZMod q)
  unfold mix
  linear_combination 2*((y : ZMod q)-(↑(y⁻¹) : ZMod q))*he

private theorem kl_mix {e : ZMod q} (he : e*e=e) (a b : ZMod q) :
    kl a b = kl (mix e a b) (mix e b a) := by
  unfold kl
  congr 1
  let σ : Equiv.Perm (ZMod q)ˣ := ⟨flipOn he, flipOn he, flip_twice he, flip_twice he⟩
  refine Fintype.sum_equiv σ _ _ fun y => ?_
  congr 1
  change _ = mix e a b * mix e ↑(y⁻¹) y + mix e b a * mix e y ↑(y⁻¹)
  rw [mix_mul he, mix_mul he]
  unfold mix
  ring

/-- An idempotent selecting a unit coefficient exists by finiteness,
including when neither coefficient is globally invertible. -/
private theorem select_unit {a b : ZMod q} (h : IsCoprime a b) :
    ∃ e : ZMod q, e*e=e ∧ IsUnit (mix e a b) := by
  have hreps : ∃ m n : ℕ, m < n ∧ a^m = a^n := by
    obtain ⟨m,n,hmn,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => a^i)
    rcases hmn.lt_or_gt with hlt | hgt
    · exact ⟨m,n,hlt,he⟩
    · exact ⟨n,m,hgt,he.symm⟩
  obtain ⟨m,n,hmn,hpow⟩ := hreps
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hmn
  let u := a^k
  have hstep : (u*a)*a^m = a^m := by
    rw [pow_succ, pow_add] at hpow
    unfold u
    exact (by ring : (a^k*a)*a^m = a^m*a^k*a).trans hpow.symm
  have hiter (r : ℕ) : (u*a)^r*a^m = a^m := by
    induction r with
    | zero => rw [pow_zero, one_mul]
    | succ r ih => rw [pow_succ, mul_assoc, hstep, ih]
  let e := (u*a)^m
  have hfix : e*a^m = a^m := hiter m
  have heq : e = u^m*a^m := mul_pow u a m
  have he : e*e=e := calc
    _ = e * (u^m*a^m) := congrArg (e * ·) heq
    _ = u^m*(e*a^m) := by ring
    _ = e := by rw [hfix, ← heq]
  have hu : e*(a*u) = e := calc
    _ = (u^m*a^m)*(a*u) := by rw [heq]
    _ = u^m*((u*a)*a^m) := by ring
    _ = e := by rw [hstep, ← heq]
  obtain ⟨x,v,hx⟩ := h.pow_left (m := m)
  have hv : (1-e)*(b*v) = 1-e := by
    have hz : (1-e)*a^m=0 := by rw [sub_mul, one_mul, hfix, sub_self]
    calc
      _ = (1-e)*(x*a^m+v*b) - x*((1-e)*a^m) := by ring
      _ = 1-e := by rw [hx,hz]; ring
  have hone : mix e a b * mix e u v = 1 := by
    rw [mix_mul he]
    unfold mix
    rw [hu,hv]
    ring
  exact ⟨e,he,⟨⟨_,_,hone,(mul_comm _ _).trans hone⟩,rfl⟩⟩

/-- Product reduction for primitive pairs of coefficients at an arbitrary
modulus. No global invertibility of a or b is assumed. -/
theorem kl_product {a b : ZMod q} (h : IsCoprime a b) : kl a b = kl (a*b) 1 := by
  obtain ⟨e,he,hk⟩ := select_unit h.symm
  have heq : mix e a b * mix e b a = a*b := by
    rw [mix_mul he]
    unfold mix
    ring
  rw [kl_mix he, ← hk.unit_spec, kl_unit, hk.unit_spec, heq]

def squareAmp (J : Finset ι) (j : ι → (ZMod q)ˣ) (y : ZMod q) : ℂ :=
  ∑ a ∈ J, stdAddChar (y * (↑(j a ^ 2) : ZMod q))

def row (J : Finset ι) (j : ι → (ZMod q)ˣ) (c : (ZMod q)ˣ) (n : ZMod q) : ℂ :=
  ∑ a ∈ J, kl ((c : ZMod q) * n * (↑(j a ^ 2) : ZMod q)) 1

/-- The phase multiplier c may be any unit, including −4 at an odd modulus. -/
theorem row_packet (J : Finset ι) (j : ι → (ZMod q)ˣ) (c : (ZMod q)ˣ) (n : ZMod q) :
    row J j c n = (↑(Real.sqrt q) : ℂ)⁻¹ *
      packet univ (fun y : (ZMod q)ˣ => (↑(c * y⁻¹) : ZMod q)) (fun y => squareAmp J j y) n := by
  unfold row
  simp only [← kl_unit]
  simp only [kl, ← mul_sum]
  congr 1
  rw [sum_comm]
  unfold packet
  refine sum_congr rfl fun y _ => ?_
  unfold squareAmp
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  simp only [← map_add_eq_mul, Units.val_mul]
  congr 1
  ring

/-- Parseval removes both factors of 1 / √q, giving exactly the moment
over the unit frequencies. -/
theorem row_parseval (J : Finset ι) (j : ι → (ZMod q)ˣ) (c : (ZMod q)ˣ) :
    (∑ n : ZMod q, ‖row J j c n‖^2) = ∑ y : (ZMod q)ˣ, ‖squareAmp J j y‖^2 := by
  have hf : Function.Injective (fun y : (ZMod q)ˣ => (↑(c * y⁻¹) : ZMod q)) := by
    intro x y h
    exact inv_injective (mul_left_cancel (Units.val_injective h : c * x⁻¹ = c * y⁻¹))
  simp_rw [row_packet, norm_mul, norm_inv, mul_pow, inv_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [← mul_sum, packet_parseval _ _ _ hf, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne q) : (q : ℝ) ≠ 0)]

/-- Extending the unit frequencies to all residues bounds the full-period
moment by q times the number of ordered pairs with equal squares. -/
theorem row_collision_bound (J : Finset ι) (j : ι → (ZMod q)ˣ) (c : (ZMod q)ˣ) :
    (∑ n : ZMod q, ‖row J j c n‖^2) ≤
      (q : ℝ) * ∑ a ∈ J, ((J.filter fun b => j a ^ 2 = j b ^ 2).card : ℝ) := by
  rw [row_parseval]
  calc
    _ = ∑ y ∈ univ.image (fun u : (ZMod q)ˣ => (u : ZMod q)), ‖squareAmp J j y‖^2 :=
      (sum_image (Units.val_injective.injOn)).symm
    _ ≤ ∑ y : ZMod q, ‖squareAmp J j y‖^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := by
      simpa only [squareAmp, Units.val_inj] using
        packet_collisions J (fun a => (↑(j a ^ 2) : ZMod q))

/-- Absorb the two unit multipliers before reducing the coefficient pair. -/
theorem primitive_row (J : Finset ι) (j : ι → (ZMod q)ˣ) (c : (ZMod q)ˣ)
    {h k : ZMod q} (hp : IsCoprime h k) :
    (∑ a ∈ J, kl ((c : ZMod q) * h * (↑(j a ^ 2) : ZMod q)) k) = row J j c (h*k) := by
  have hu (v : (ZMod q)ˣ) : IsCoprime (v : ZMod q) k :=
    ⟨↑(v⁻¹),0,by rw [Units.inv_mul, zero_mul, add_zero]⟩
  unfold row
  refine sum_congr rfl fun a _ => ?_
  rw [kl_product (((hu c).mul_left hp).mul_left (hu (j a ^ 2)))]
  congr 1
  ring

/-- The index t may record several occurrences of a pair. The input D
bounds the total number of occurrences with a given product modulo q. -/
theorem grouped_moment {κ : Type*} (J : Finset ι) (j : ι → (ZMod q)ˣ) (c : (ZMod q)ˣ)
    (S : Finset κ) (h k : κ → ZMod q) (hp : ∀ t ∈ S, IsCoprime (h t) (k t))
    (D : ℕ) (hd : ∀ n, (S.filter fun t => h t * k t = n).card ≤ D) :
    (∑ t ∈ S, ‖∑ a ∈ J, kl ((c : ZMod q) * h t * (↑(j a ^ 2) : ZMod q)) (k t)‖^2) ≤
      (D : ℝ) * ((q : ℝ) * ∑ a ∈ J, ((J.filter fun b => j a ^ 2 = j b ^ 2).card : ℝ)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (row_collision_bound J j c) (Nat.cast_nonneg D))
  rw [← sum_fiberwise S (fun t => h t * k t), mul_sum]
  refine sum_le_sum fun n _ => ?_
  calc
    _ = ∑ _t ∈ S.filter (fun t => h t * k t = n), ‖row J j c n‖^2 := by
      refine sum_congr rfl fun t ht => ?_
      obtain ⟨ht,he⟩ := mem_filter.mp ht
      rw [primitive_row J j c (hp t ht), he]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd n)) (sq_nonneg _)

end

end GrossCrossings.Directional.CrossDual
