import GrossCrossings.Directional.FrobeniusRow
import GrossCrossings.Directional.FrobeniusRows
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Fintype.BigOperators

/-!
# The zero-error branch of the fixed-modulus tail

For a fixed multiplier, count the smallest row by divisibility and the
other rows by the rational strip estimate. Then use the totient to sum
over all multipliers with the given gcd. No choice of integer witness
is required to be unique.
-/

open Finset GrossCrossings.Directional.FrobeniusWitness
open GrossCrossings.Directional.FrobeniusRows

namespace GrossCrossings.Directional.FrobeniusZero

variable {q t k : ℕ} {δ A : ℝ}

private theorem denominator_pos (hq : 0 < q) (t : ℕ) : 0 < q / t.gcd q :=
  Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right t q)) (Nat.gcd_pos_of_pos_right t hq)

/-- The count in the smallest row at a real endpoint. -/
theorem count_anchor (hq : 0 < q) (hA : 0 ≤ A)
    (s : Finset ℕ) (hs : ∀ x ∈ s, 0 < x ∧ (x : ℝ) ≤ A ∧ ∃ b : ℤ, err t q x b = 0) :
    (#s : ℝ) ≤ A / (↑(q / t.gcd q) : ℝ) := by
  have hsub : s ⊆ (Icc 1 ⌊A⌋₊).filter (fun x => q ∣ t*x) := by
    intro x hx
    obtain ⟨hp, hu, b, hb⟩ := hs x hx
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, Nat.le_floor hu⟩,
      (divisible_iff hq).mpr (denominator_dvd hq hb)⟩
  have hc := card_le_card hsub
  rw [zero_count hq] at hc
  apply (le_div_iff₀ (Nat.cast_pos.mpr (denominator_pos hq t) : (0 : ℝ) < _)).mpr
  refine le_trans ?_ (Nat.floor_le hA)
  exact_mod_cast (Nat.le_div_iff_mul_le (denominator_pos hq t)).mp hc

/-- Pass from the approximation t/q to its reduced form. Only the
existence of a translate is assumed for each coordinate. -/
theorem count_other (hq : 0 < q) (hδ : 0 ≤ δ)
    (hvA : (↑(q / t.gcd q) : ℝ) ≤ A) (hAq : A ≤ q)
    (hsep : (t.gcd q : ℝ) ≤ δ * (q : ℝ)^2)
    (s : Finset ℕ) (hs : ∀ x ∈ s, (x : ℝ) ≤ A ∧
      ∃ b : ℤ, |(t : ℝ) / q * x - (b : ℝ)| ≤ δ * x) :
    (#s : ℝ) ≤ 10 * δ * q * A := by
  classical
  let k := t.gcd q
  let v := q/k
  let z := t/k
  have hk : 0 < k := Nat.gcd_pos_of_pos_right t hq
  have hv : 0 < v := denominator_pos hq t
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hvR : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkv : (k : ℝ) * v = q := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right t q)
  have hkz : (k : ℝ) * z = t := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left t q)
  have hc : IsCoprime (z : ℤ) (v : ℤ) := (Nat.coprime_div_gcd_div_gcd hk).isCoprime
  have hratio : (t : ℝ)/q = (z : ℝ)/v := by
    rw [div_eq_div_iff hqR.ne' hvR.ne', ← hkv, ← hkz]
    ring
  have h1 : (1 : ℝ) ≤ δ * q * v := by
    apply (mul_le_mul_iff_left₀ hkR).mp
    rw [one_mul, mul_assoc, mul_comm (v : ℝ), hkv]
    exact hsep.trans_eq (by ring)
  choose! b hb using (show ∀ x ∈ s, ∃ b : ℤ,
    |(t : ℝ) / q * x - (b : ℝ)| ≤ δ * x from fun x hx => (hs x hx).2)
  let p (x : ℕ) := (x, b x)
  have hinj : Function.Injective p := fun _ _ h => congrArg Prod.fst h
  rw [← card_image_of_injective s hinj]
  apply FrobeniusRow.row_bound_ten _ hv hc hδ hvA hAq h1
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  have hu := (hs x hx).1
  refine ⟨hu, ?_⟩
  have hh := hb x hx
  rw [hratio, div_mul_eq_mul_div, div_sub' hvR.ne', abs_div,
    abs_of_pos hvR, div_le_iff₀ hvR] at hh
  change |((z : ℤ) : ℝ) * x - v * (b x : ℝ)| ≤ 2 * δ * v * A
  rw [Int.cast_natCast]
  have hA0 := (Nat.cast_nonneg _).trans hu
  have hm := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ δ * v)
  have hpos : 0 ≤ δ * v * A := by positivity
  linarith only [hh, hm, hpos]

/-- Nonzero multipliers with fixed gcd. -/
def multipliers (q k : ℕ) : Finset ℕ :=
  (Ico 1 q).filter fun t => t.gcd q = k

theorem card_multipliers (hq : 0 < q) (k : ℕ) :
    #(multipliers q k) ≤ Nat.totient (q/k) := by
  rw [Nat.totient]
  apply card_le_card_of_injOn (fun t => t/k)
  · intro t ht
    obtain ⟨htq, ht⟩ := mem_filter.mp ht
    change t.gcd q = k at ht
    rw [← ht]
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.div_lt_div_of_lt_of_dvd
      (Nat.gcd_dvd_right t q) (mem_Ico.mp htq).2),
      (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right t hq)).symm⟩
  · intro t ht s hs he
    have hdt : k ∣ t := by rw [← (mem_filter.mp ht).2]; exact Nat.gcd_dvd_left t q
    have hds : k ∣ s := by rw [← (mem_filter.mp hs).2]; exact Nat.gcd_dvd_left s q
    change t/k = s/k at he
    rw [← Nat.mul_div_cancel' hdt, he, Nat.mul_div_cancel' hds]

variable {ι : Type*} {U : ι → ℝ} {ℓ : ι}

/-- The row indexed by ℓ has zero signed error. -/
def Witness (q t : ℕ) (δ : ℝ) (ℓ : ι) (a : ι → ℕ) : Prop :=
  ∃ b : ι → ℤ, err t q (a ℓ) (b ℓ) = 0 ∧
    ∀ i, |(t : ℝ) / q * a i - (b i : ℝ)| ≤ δ * a i

/-- The smallest scale fits the denominator. Joint primitivity gives
a nonzero error in another row, hence the needed separation. -/
theorem denominator_and_separation [Fintype ι] {a : ι → ℕ}
    (hp : Primitive a q) (ht : 1 ≤ t) (htq : t < q) (hδ : 0 ≤ δ)
    (ha : ∀ i, 0 < a i) (haq : ∀ i, a i ≤ q) (hw : Witness q t δ ℓ a) :
    q / t.gcd q ≤ a ℓ ∧ (t.gcd q : ℝ) ≤ δ * (q : ℝ)^2 := by
  obtain ⟨b, hzero, herr⟩ := hw
  have hq : 0 < q := by omega
  obtain ⟨i, hi⟩ := FrobeniusUpper.relation_nonzero hp ht htq b
  refine ⟨Nat.le_of_dvd (ha ℓ) (denominator_dvd hq hzero), ?_⟩
  simpa only [pow_zero, mul_one] using
    (error_index (j := 0) hq hδ (by simpa using haq i) (herr i) hi)

variable [Fintype ι] [DecidableEq ι]

/-- Count all tuples in one box for a fixed multiplier. No lower
endpoint other than positivity is needed. -/
theorem count_fixed (ht : 1 ≤ t) (htq : t < q) (hδ : 0 ≤ δ)
    (hU : ∀ i, 0 ≤ U i) (hUq : ∀ i, U i ≤ q) (hmin : ∀ i, U ℓ ≤ U i)
    (s : Finset (ι → ℕ))
    (hs : ∀ a ∈ s, Primitive a q ∧ (∀ i, 0 < a i ∧ (a i : ℝ) ≤ U i) ∧
      Witness q t δ ℓ a) :
    (#s : ℝ) ≤ U ℓ / (↑(q / t.gcd q) : ℝ) *
      ∏ i ∈ univ.erase ℓ, (10 * δ * q * U i) := by
  classical
  have hq : 0 < q := by omega
  rcases s.eq_empty_or_nonempty with he | ⟨a, ha⟩
  · rw [he, card_empty, Nat.cast_zero]
    exact mul_nonneg (div_nonneg (hU _) (Nat.cast_nonneg _))
      (prod_nonneg fun i _ => mul_nonneg (by positivity) (hU i))
  obtain ⟨hp, hu, hw⟩ := hs a ha
  have haq (i : ι) : a i ≤ q := by exact_mod_cast (hu i).2.trans (hUq i)
  obtain ⟨hv, hsep⟩ := denominator_and_separation hp ht htq hδ
    (fun i => (hu i).1) haq hw
  have hvU (i : ι) : (↑(q / t.gcd q) : ℝ) ≤ U i :=
    (Nat.cast_le.mpr hv).trans ((hu ℓ).2.trans (hmin i))
  let c (i : ι) := s.image fun a => a i
  have hsub : s ⊆ Fintype.piFinset c := by
    intro x hx
    exact Fintype.mem_piFinset.mpr fun i => mem_image.mpr ⟨x, hx, rfl⟩
  have hanchor : (#(c ℓ) : ℝ) ≤ U ℓ / (↑(q / t.gcd q) : ℝ) := by
    apply count_anchor hq (hU ℓ)
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨_, h, b, hz, _⟩ := hs x hx
    exact ⟨(h ℓ).1, (h ℓ).2, b ℓ, hz⟩
  have hrest (i : ι) : (#(c i) : ℝ) ≤ 10 * δ * q * U i := by
    apply count_other hq hδ (hvU i) (hUq i) hsep
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨_, h, b, _, hb⟩ := hs x hx
    exact ⟨(h i).2, b i, hb i⟩
  apply le_trans (Nat.cast_le.mpr (card_le_card hsub))
  rw [Fintype.card_piFinset, Nat.cast_prod, ← mul_prod_erase univ _ (mem_univ ℓ)]
  exact mul_le_mul hanchor
    (prod_le_prod (fun i _ => Nat.cast_nonneg _) fun i _ => hrest i)
    (prod_nonneg fun i _ => Nat.cast_nonneg _) (div_nonneg (hU ℓ) (Nat.cast_nonneg _))

/-- Counting and arithmetic support simultaneously. Ties among the
smallest coordinates may be settled by any fixed choice of index. -/
theorem dyadic_box {j : ι → ℕ}
    (ht : 1 ≤ t) (htq : t < q) (hδ : 0 ≤ δ)
    (hU : ∀ i, U i = (q : ℝ) / 2^(j i))
    (hUq : ∀ i, U i ≤ q) (hmin : ∀ i, j i ≤ j ℓ)
    (s : Finset (ι → ℕ))
    (hs : ∀ a ∈ s, Primitive a q ∧ (∀ i, 0 < a i ∧ (a i : ℝ) ≤ U i) ∧
      Witness q t δ ℓ a) :
    (#s : ℝ) ≤ U ℓ / (↑(q / t.gcd q) : ℝ) *
      (∏ i ∈ univ.erase ℓ, (10 * δ * q * U i)) ∧
    (s.Nonempty → (∀ i, 2^(j i) ≤ t.gcd q) ∧
      ∃ i, (t.gcd q : ℝ) * 2^(j i) ≤ δ * (q : ℝ)^2) := by
  have hp (i : ι) : 0 ≤ U i := by rw [hU]; positivity
  have hle (i : ι) : U ℓ ≤ U i := by
    rw [hU, hU]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hmin i))
  refine ⟨count_fixed ht htq hδ hp hUq hle s hs, ?_⟩
  rintro ⟨a, ha⟩
  obtain ⟨hprim, hu, b, hz, hb⟩ := hs a ha
  have hbox (i : ι) : a i * 2^(j i) ≤ q := by
    have hi := (hu i).2
    rw [hU, le_div_iff₀ (by positivity : (0 : ℝ) < 2^(j i))] at hi
    exact_mod_cast hi
  obtain ⟨h1, i, _, _, h2⟩ := zero_support hprim ht htq (fun i => (hu i).1)
    hδ hbox hmin hb hz
  exact ⟨h1, i, h2⟩

end GrossCrossings.Directional.FrobeniusZero
