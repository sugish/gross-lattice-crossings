import GrossCrossings.Directional.FrobeniusUpper
import Mathlib.Data.Int.Interval

/-!
# Short relations in dyadic boxes

For the smallest row, a nonzero error determines the multiplier modulo
q / gcd(a,q). With zero error it is the coordinate which must be a
multiple of q / gcd(t,q). Keep the signed error, also at even moduli.
-/

open Finset GrossCrossings.Directional.FrobeniusWitness

namespace GrossCrossings.Directional.FrobeniusRows

variable {q t a m T : ℕ} {b : ℤ}

/-- In the nonzero case one can interchange t and a. -/
def err (t q a : ℕ) (b : ℤ) : ℤ := (t : ℤ) * a - (q : ℤ) * b

theorem gcd_dvd_err (t q a : ℕ) (b : ℤ) : (t.gcd q : ℤ) ∣ err t q a b := by
  have hl : (t.gcd q : ℤ) ∣ (t : ℤ) := by exact_mod_cast Nat.gcd_dvd_left t q
  have hr : (t.gcd q : ℤ) ∣ (q : ℤ) := by exact_mod_cast Nat.gcd_dvd_right t q
  exact dvd_sub (dvd_mul_of_dvd_left hl _) (dvd_mul_of_dvd_left hr _)

theorem gcd_le_error (he : err t q a b ≠ 0) :
    (t.gcd q : ℤ) ≤ |err t q a b| :=
  Int.le_of_dvd (abs_pos.mpr he) ((dvd_abs _ _).mpr (gcd_dvd_err t q a b))

/-- Reduction to lowest terms, allowing a composite modulus. -/
theorem divisible_iff (hq : 0 < q) : q ∣ t*a ↔ q / t.gcd q ∣ a := by
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_pos_of_pos_right t hq)]
  constructor
  · intro h
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd h (dvd_mul_right _ _)
  · intro h
    apply h.trans
    obtain ⟨r, hr⟩ := Nat.gcd_dvd_left t q
    exact ⟨r, by rw [mul_assoc, mul_comm a, ← mul_assoc, ← hr]⟩

theorem denominator_dvd (hq : 0 < q) (he : err t q a b = 0) :
    q / t.gcd q ∣ a := by
  apply (divisible_iff hq).mp
  have hd : (q : ℤ) ∣ ((t*a : ℕ) : ℤ) := by
    refine ⟨b, ?_⟩
    rw [Nat.cast_mul]
    exact sub_eq_zero.mp he
  exact_mod_cast hd

private theorem denominator_pos (hq : 0 < q) (t : ℕ) : 0 < q / t.gcd q :=
  Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right t q)) (Nat.gcd_pos_of_pos_right t hq)

/-- Exact number of smallest positive coordinates with zero error,
for a fixed multiplier and an inclusive integral cutoff. -/
theorem zero_count (hq : 0 < q) (t m : ℕ) :
    #((Icc 1 m).filter fun a => q ∣ t*a) = m / (q / t.gcd q) := by
  let v := q / t.gcd q
  have hv : 0 < v := denominator_pos hq t
  have hc : #(Icc 1 (m/v)) = #((Icc 1 m).filter fun a => q ∣ t*a) := by
    refine card_bij (fun i _ => v*i) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hl, hu⟩ := mem_Icc.mp hi
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hv hl, ?_⟩,
        (divisible_iff hq).mpr (dvd_mul_right v i)⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hv).mp hu
    · exact fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hv
    · intro y hy
      obtain ⟨hy', hd⟩ := mem_filter.mp hy
      obtain ⟨hl, hu⟩ := mem_Icc.mp hy'
      obtain ⟨i, hi⟩ := (divisible_iff hq).mp hd
      change y = v*i at hi
      subst y
      exact ⟨i, mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hl,
        (Nat.le_div_iff_mul_le hv).mpr (by rwa [mul_comm])⟩, rfl⟩
  rw [← hc, Nat.card_Icc]
  exact Nat.add_sub_cancel _ _

private def code (t q : ℕ) (p : ℕ × ℤ) : ℤ × ℕ :=
  (err t q p.1 p.2 / (t.gcd q : ℤ), p.1 / (q / t.gcd q))

/-- The error divided by the gcd and the quotient by the reduced
denominator recover the row, including the integer translate. -/
private theorem code_injective (hq : 0 < q) (t : ℕ) : Function.Injective (code t q) := by
  rintro ⟨x,c⟩ ⟨y,d⟩ he
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  change err t q x c / (t.gcd q : ℤ) = err t q y d / (t.gcd q : ℤ) at h1
  change x / (q / t.gcd q) = y / (q / t.gcd q) at h2
  have heq : err t q x c = err t q y d := by
    rw [← Int.ediv_mul_cancel (gcd_dvd_err t q x c), h1, Int.ediv_mul_cancel (gcd_dvd_err ..)]
  unfold err at heq
  have hm : t*x ≡ t*y [MOD q] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨d-c, ?_⟩
    rw [Nat.cast_mul, Nat.cast_mul]
    linarith only [heq]
  have hm' := Nat.ModEq.cancel_left_div_gcd hq hm
  rw [Nat.gcd_comm] at hm'
  have hxy : x = y := by
    calc
      x = _ := (Nat.mod_add_div x (q / t.gcd q)).symm
      _ = y := by rw [show x % (q / t.gcd q) = y % (q / t.gcd q) from hm',
        h2, Nat.mod_add_div]
  subst y
  have hcd : c = d := mul_left_cancel₀ (by positivity : (q : ℤ) ≠ 0)
    (by linarith only [heq] : (q : ℤ)*c = q*d)
  subst d
  rfl

private theorem code_bound (hq : 0 < q) (he : |err t q a b| ≤ (T : ℤ)) :
    (code t q (a,b)).1 ∈ Icc (-(↑(T / t.gcd q) : ℤ)) (↑(T / t.gcd q) : ℤ) := by
  let e := (code t q (a,b)).1
  have heq : e * (t.gcd q : ℤ) = err t q a b := Int.ediv_mul_cancel (gcd_dvd_err ..)
  have hl : |e| * (t.gcd q : ℤ) ≤ (T : ℤ) := by
    rw [← abs_of_nonneg (Int.natCast_nonneg (t.gcd q)), ← abs_mul, heq]
    exact he
  rw [Int.abs_eq_natAbs] at hl
  have hn : e.natAbs * t.gcd q ≤ T := by exact_mod_cast hl
  have hb := (Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_right t hq)).mpr hn
  apply mem_Icc.mpr
  apply abs_le.mp
  rw [Int.abs_eq_natAbs]
  exact Int.ofNat_le.mpr hb

/-- All signed integer rows in a strip, before eliminating repeated coordinates. -/
theorem strip_count (hq : 0 < q) (s : Finset (ℕ × ℤ))
    (hm : ∀ p ∈ s, p.1 ≤ m)
    (hT : ∀ p ∈ s, |err t q p.1 p.2| ≤ (T : ℤ)) :
    #s ≤ (2 * (T / t.gcd q) + 1) * (m / (q / t.gcd q) + 1) := by
  let e := (↑(T / t.gcd q) : ℤ)
  have hs : Set.MapsTo (code t q) (↑s)
      (↑((Icc (-e) e) ×ˢ range (m / (q / t.gcd q) + 1))) := by
    intro p hp
    exact mem_product.mpr ⟨code_bound hq (hT p hp),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hm p hp)))⟩
  refine (card_le_card_of_injOn _ hs (code_injective hq t).injOn).trans ?_
  rw [card_product, Int.card_Icc, card_range]
  apply Nat.mul_le_mul_right
  dsimp [e]
  omega

/-- Fix a coordinate. Across all multipliers below q, the number of
nonzero signed errors of size at most T, counted with their witnesses,
is at most 2T even for composite q. -/
theorem nonzero_count (hq : 0 < q) (s : Finset (ℕ × ℤ))
    (ht : ∀ p ∈ s, p.1 < q)
    (hne : ∀ p ∈ s, err a q p.1 p.2 ≠ 0)
    (hT : ∀ p ∈ s, |err a q p.1 p.2| ≤ (T : ℤ)) :
    #s ≤ 2*T := by
  let e := (↑(T / a.gcd q) : ℤ)
  have hs : Set.MapsTo (code a q) (↑s)
      (↑(((Icc (-e) e).erase 0) ×ˢ range (a.gcd q))) := by
    intro p hp
    refine mem_product.mpr ⟨mem_erase.mpr ⟨?_, code_bound hq (hT p hp)⟩, ?_⟩
    · intro hz
      have heq : (code a q p).1 * (a.gcd q : ℤ) = err a q p.1 p.2 :=
        Int.ediv_mul_cancel (gcd_dvd_err ..)
      rw [hz, zero_mul] at heq
      exact hne p hp heq.symm
    · apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul (denominator_pos hq a)).mpr
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
      exact ht p hp
  refine (card_le_card_of_injOn _ hs (code_injective hq a).injOn).trans ?_
  have he : 0 ≤ e := Int.natCast_nonneg _
  have h0 : 0 ∈ Icc (-e) e := mem_Icc.mpr ⟨neg_nonpos.mpr he, he⟩
  rw [card_product, card_erase_of_mem h0, Int.card_Icc, card_range]
  calc
    _ = 2 * (T / a.gcd q) * a.gcd q := by
      congr 1
      dsimp [e]
      omega
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)

/-! ## Support of the zero branch -/

/-- The short relation at a nonzero row restricts its dyadic exponent. -/
theorem error_index {δ : ℝ} {j : ℕ} (hq : 0 < q) (hδ : 0 ≤ δ)
    (hbox : a * 2^j ≤ q)
    (happrox : |(t : ℝ) / q * a - (b : ℝ)| ≤ δ * a)
    (hne : err t q a b ≠ 0) :
    (t.gcd q : ℝ) * 2^j ≤ δ * (q : ℝ)^2 := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h1 : (t.gcd q : ℝ) ≤ |(t : ℝ)*a - (q : ℝ)*b| := by
    unfold err at hne
    have h := gcd_le_error (t := t) (q := q) (a := a) (b := b) hne
    unfold err at h
    exact_mod_cast h
  rw [div_mul_eq_mul_div, div_sub' hqR.ne', abs_div, abs_of_pos hqR,
      div_le_iff₀ hqR] at happrox
  have hboxR : (a : ℝ) * 2^j ≤ q := by exact_mod_cast hbox
  calc
    _ ≤ δ * a * q * 2^j := mul_le_mul_of_nonneg_right (h1.trans happrox) (by positivity)
    _ = δ * q * ((a : ℝ) * 2^j) := by ring
    _ ≤ δ * q * q := mul_le_mul_of_nonneg_left hboxR (by positivity)
    _ = _ := by ring

variable {ι : Type*} {A j : ι → ℕ} {B : ι → ℤ} {ℓ : ι}

/-- If the smallest box row has exact zero error, the reduced denominator
fits inside it, placing every row in the first log2(gcd)+1 bands. -/
theorem zero_indices (hq : 0 < q) (ha : 0 < A ℓ) (hbox : A ℓ * 2^(j ℓ) ≤ q)
    (hmin : ∀ i, j i ≤ j ℓ) (hzero : err t q (A ℓ) b = 0) :
    ∀ i, 2^(j i) ≤ t.gcd q := by
  have hv := denominator_pos hq t
  have hl := Nat.le_of_dvd ha (denominator_dvd hq hzero)
  intro i
  apply Nat.le_of_mul_le_mul_left _ hv
  calc
    _ ≤ A ℓ * 2^(j ℓ) := Nat.mul_le_mul hl (Nat.pow_le_pow_right (by decide) (hmin i))
    _ ≤ q := hbox
    _ = _ := (Nat.div_mul_cancel (Nat.gcd_dvd_right t q)).symm

variable [Fintype ι]

/-- The zero branch has a second, nonzero row, including when coordinates tie. -/
theorem zero_support {δ : ℝ} (hp : Primitive A q) (ht : 1 ≤ t) (htq : t < q)
    (ha : ∀ i, 0 < A i) (hδ : 0 ≤ δ)
    (hbox : ∀ i, A i * 2^(j i) ≤ q) (hmin : ∀ i, j i ≤ j ℓ)
    (happrox : ∀ i, |(t : ℝ) / q * A i - (B i : ℝ)| ≤ δ * A i)
    (hzero : err t q (A ℓ) (B ℓ) = 0) :
    (∀ i, 2^(j i) ≤ t.gcd q) ∧
    ∃ i, i ≠ ℓ ∧ err t q (A i) (B i) ≠ 0 ∧
      (t.gcd q : ℝ) * 2^(j i) ≤ δ * (q : ℝ)^2 := by
  have hq : 0 < q := by omega
  obtain ⟨i, hi⟩ := FrobeniusUpper.relation_nonzero hp ht htq B
  refine ⟨zero_indices hq (ha ℓ) (hbox ℓ) hmin hzero, i, ?_, hi,
    error_index hq hδ (hbox i) (happrox i) hi⟩
  exact fun he => hi (by subst i; exact hzero)

/-- Multiplicative form of the sum-of-indices bound. The input consists
of one exceptional index plus the common cap on every index. -/
theorem product_support {k : ℕ} {J : ℝ} (hk : 0 < k) (hn : 2 ≤ Fintype.card ι)
    (hb : ∀ i, 2^(j i) ≤ k)
    (hi : ∃ i, (k : ℝ) * 2^(j i) ≤ J) :
    (k : ℝ) ≤ J ∧ (2 : ℝ)^(∑ i, j i) ≤ J * (k : ℝ)^(Fintype.card ι - 2) := by
  classical
  obtain ⟨i, hi⟩ := hi
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hJ : (k : ℝ) ≤ J :=
    (le_mul_of_one_le_right hkR.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans hi
  have hprod : (∏ u ∈ univ.erase i, (2 : ℝ)^(j u)) ≤
      (k : ℝ)^(Fintype.card ι - 1) := by
    calc
      _ ≤ ∏ _u ∈ univ.erase i, (k : ℝ) :=
        prod_le_prod (fun _ _ => by positivity) (fun u _ => by exact_mod_cast hb u)
      _ = _ := by rw [prod_const, card_erase_of_mem (mem_univ _), card_univ]
  refine ⟨hJ, (mul_le_mul_iff_left₀ hkR).mp ?_⟩
  calc
    _ = (∏ u ∈ univ.erase i, (2 : ℝ)^(j u)) * ((k : ℝ) * 2^(j i)) := by
      rw [mul_comm (k : ℝ), ← mul_assoc,
        prod_erase_mul _ (fun u => (2 : ℝ)^(j u)) (mem_univ i), prod_pow_eq_pow_sum]
    _ ≤ (k : ℝ)^(Fintype.card ι - 1) * J :=
      mul_le_mul hprod hi (by positivity) (by positivity)
    _ = _ := by
      rw [show Fintype.card ι - 1 = Fintype.card ι - 2 + 1 by omega, pow_succ]
      ring

/-- At threshold Y the zero branch uses no gcd larger than Y^n. -/
theorem divisor_cutoff {k : ℕ} {J Y : ℝ} (hk : 0 < k) (hn : 2 ≤ Fintype.card ι)
    (hY : 0 ≤ Y) (he : J^Fintype.card ι = Y^Fintype.card ι * 2^(∑ i, j i))
    (hb : ∀ i, 2^(j i) ≤ k) (hi : ∃ i, (k : ℝ) * 2^(j i) ≤ J) :
    (k : ℝ) ≤ Y^Fintype.card ι := by
  obtain ⟨hl, hcap⟩ := product_support hk hn hb hi
  have hJ : 0 < J := lt_of_lt_of_le (Nat.cast_pos.mpr hk) hl
  refine hl.trans ((mul_le_mul_iff_left₀
    (show 0 < J * (k : ℝ)^(Fintype.card ι - 2) by positivity)).mp ?_)
  calc
    _ = (k : ℝ)^(Fintype.card ι - 2) * J^2 := by ring
    _ ≤ J^(Fintype.card ι - 2) * J^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl _) (by positivity)
    _ = J^Fintype.card ι := by rw [← pow_add, Nat.sub_add_cancel hn]
    _ = _ := he
    _ ≤ _ := mul_le_mul_of_nonneg_left hcap (by positivity)

end GrossCrossings.Directional.FrobeniusRows
