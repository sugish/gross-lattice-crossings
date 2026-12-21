import GrossCrossings.Directional.FrobeniusReflection
import GrossCrossings.Directional.FrobeniusStripCount

/-!
# Multiplicity of a primitive sample in a short positive strip

The residue rows are collinear because every two-row minor is smaller
than the modulus. After folding the sample into its upper half, the gap
inequality separates these rows in a single maximal coordinate. Packing
their projections together with zero avoids an additive endpoint error.
-/

open Finset
open GrossCrossings.Directional.FrobeniusStripCount
open GrossCrossings.Directional.FrobeniusReflection
open GrossCrossings.Directional.FrobeniusWitness

namespace GrossCrossings.Directional.FrobeniusMultiplicity

variable {ι : Type*} {q L : ℕ} {a : ι → ℕ}

private def row (q : ℕ) (a : ι → ℕ) (t : ℕ) (i : ι) := t * a i % q

private lemma distinct [Fintype ι] {t u : ℕ} (hp : Primitive a q) (htu : t < u) (hu : u < q) :
    ∃ i, row q a t i ≠ row q a u i := by
  by_contra! h
  have hd (i : ι) : q ∣ (u - t) * a i := by
    rw [Nat.sub_mul]
    exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right _ htu.le)).mp (h i)
  have hsum : q ∣ univ.gcd (fun i => (u - t) * a i) :=
    Finset.dvd_gcd fun i _ => hd i
  rw [Finset.gcd_mul_left, normalize_eq] at hsum
  have hc : q.Coprime (univ.gcd a) := primitive_iff.mp hp
  have hqu := Nat.le_of_dvd (Nat.sub_pos_of_lt htu) (hc.dvd_of_dvd_mul_right hsum)
  omega

private lemma minor {t u : ℕ} (hL : L * L < q)
    (ht : ∀ i, row q a t i ≤ L) (hu : ∀ i, row q a u i ≤ L) (i j : ι) :
    row q a t i * row q a u j = row q a t j * row q a u i := by
  have he : t * a i * (u * a j) = t * a j * (u * a i) := by ring
  have hc := (Nat.mod_modEq (t * a i) q).mul (Nat.mod_modEq (u * a j) q)
  rw [he] at hc
  exact (hc.trans ((Nat.mod_modEq (t * a j) q).mul (Nat.mod_modEq (u * a i) q)).symm
    ).eq_of_lt_of_lt ((Nat.mul_le_mul (ht i) (hu j)).trans_lt hL)
      ((Nat.mul_le_mul (ht j) (hu i)).trans_lt hL)

private lemma dominant {v t u : ℕ} {i : ι} (hL : L * L < q)
    (hv : ∀ j, row q a v j ≤ L) (hi : 0 < row q a v i)
    (hmax : ∀ j, row q a v j ≤ row q a v i)
    (ht : ∀ j, row q a t j ≤ L) (hu : ∀ j, row q a u j ≤ L) (j : ι) :
    |(row q a t j : ℝ) - row q a u j| ≤ |(row q a t i : ℝ) - row q a u i| := by
  have he (s : ℕ) (hs : ∀ j, row q a s j ≤ L) :
      (row q a v i : ℝ) * row q a s j = (row q a v j : ℝ) * row q a s i := by
    exact_mod_cast minor hL hv hs i j
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hi : (0 : ℝ) < row q a v i)).mp
  calc
    _ = (row q a v j : ℝ) * |(row q a t i : ℝ) - row q a u i| := by
      rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (row q a v i)),
        ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (row q a v j))]
      rw [← abs_mul, ← abs_mul, mul_sub, mul_sub, he t ht, he u hu]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hmax j)) (abs_nonneg _)

private def signed (q : ℕ) (a : ι → ℕ) (t u : ℕ) (i : ι) : ℤ :=
  let z := (row q a t i : ℤ) - row q a u i
  if q - a i ≤ a i then z else -z

private lemma signed_mod (t u : ℕ) (i : ι) (hi : a i ≤ q) :
    signed q a t u i ≡ ((t : ℤ) - u) * reflect q a i [ZMOD q] := by
  have hr (s : ℕ) : (row q a s i : ℤ) ≡ (s : ℤ) * a i [ZMOD q] := by
    rw [← Nat.cast_mul]
    exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
  have he := (hr t).sub (hr u)
  rw [← sub_mul] at he
  unfold signed reflect
  dsimp only
  split
  · next h =>
      rw [max_eq_left h]
      exact he
  · next h =>
      rw [max_eq_right (le_of_not_ge h), Nat.cast_sub hi]
      have hc := ((Int.modEq_zero_iff_dvd.mpr (dvd_refl (q : ℤ))).sub
        (Int.ModEq.refl (a i : ℤ))).mul_left ((t : ℤ) - u)
      rw [zero_sub, mul_neg] at hc
      exact he.neg.trans hc.symm

private lemma separated [Fintype ι] {t u : ℕ} (ha : a ∈ sample ι q)
    (htu : t < u) (hu : u < q) {d : ℝ} (hd : 0 ≤ d)
    (he : ∀ i, |(row q a t i : ℝ) - row q a u i| ≤ d) :
    1 ≤ 6 * (f (reflect q a) q : ℝ) / (q : ℝ) ^ 2 * d := by
  have hq : 0 < q := by omega
  have hq' : (0 : ℝ) < q := by positivity
  have hw : ∃ i, signed q a t u i ≠ 0 := by
    obtain ⟨i, hi⟩ := distinct (mem_sample.mp ha).2 htu hu
    refine ⟨i, ?_⟩
    have hn : (row q a t i : ℤ) - row q a u i ≠ 0 := by omega
    unfold signed
    dsimp only
    split
    · exact hn
    · exact neg_ne_zero.mpr hn
  have hb (i : ι) : |(signed q a t u i : ℝ)| ≤ (2 * d / q) * reflect q a i := by
    have hq₂ : (q : ℝ) ≤ 2 * (reflect q a i : ℝ) := by exact_mod_cast half_le q a i
    calc
      _ = |(row q a t i : ℝ) - row q a u i| := by
        unfold signed
        dsimp only
        split <;> simp only [Int.cast_neg, abs_neg, Int.cast_sub, Int.cast_natCast]
      _ ≤ d := he i
      _ ≤ _ := by
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left hq₂ hd]
  have h := relation_lower (mem_sample.mp (reflect_mem ha)).2 hq hw
    (fun i => signed_mod t u i ((mem_sample.mp ha).1 i).2) (by positivity) hb
  field_simp at h ⊢
  linarith

private lemma packing {T : Finset ℕ} {B : ℝ} (hB : 0 ≤ B) (x : ℕ → ℕ)
    (hx : ∀ t ∈ T, x t ≤ L)
    (hsep : ∀ t ∈ T, ∀ u ∈ T, t < u → 1 ≤ B * |(x t : ℝ) - x u|) :
    (#T : ℝ) ≤ B * L + 1 := by
  let code (t : ℕ) := ⌊B * x t⌋₊
  have hinj (t : ℕ) (ht : t ∈ T) (u : ℕ) (hu : u ∈ T) (htu : t < u) :
      code t ≠ code u := by
    intro he
    have h := hsep t ht u hu htu
    rw [← abs_of_nonneg hB, ← abs_mul, mul_sub] at h
    have hlt (v : ℕ) : B * x v < (code v : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle (v : ℕ) : (code v : ℝ) ≤ B * x v := Nat.floor_le (by positivity)
    have ht₁ := hlt t
    have ht₂ := hle t
    rw [he] at ht₁ ht₂
    have hh : |B * (x t : ℝ) - B * (x u : ℝ)| < 1 :=
      abs_lt.mpr ⟨by linarith [hlt u], by linarith [hle u]⟩
    exact h.not_gt hh
  have hc : #T ≤ #(range (⌊B * L⌋₊ + 1)) := by
    apply card_le_card_of_injOn code
    · intro t ht
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hx t ht)) hB)))
    · intro t ht u hu he
      rcases lt_trichotomy t u with h | h | h
      · exact False.elim (hinj t ht u hu h he)
      · exact h
      · exact False.elim (hinj u hu t ht h he.symm)
  rw [card_range] at hc
  have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_add, Nat.cast_one] at hc'
  exact hc'.trans (add_le_add_left (Nat.floor_le (by positivity)) _)

/-- The multiplicity estimate used before (2) in the strip-count proof. -/
theorem multiplicity {n q L : ℕ} (hn : 2 ≤ n) (hq : 1 < q) (hL : L ^ 3 ≤ q)
    {a : Fin n → ℕ} (ha : a ∈ sample (Fin n) q) :
    (((range q).filter (fun t => ∀ i, a i ∈ strip q t L)).card : ℝ) ≤
      6 * (f (reflect q a) q : ℝ) / (q : ℝ) ^ 2 * L := by
  let S := (range q).filter (fun t => ∀ i, a i ∈ strip q t L)
  let B := 6 * (f (reflect q a) q : ℝ) / (q : ℝ) ^ 2
  have hB : 0 ≤ B := by unfold B; positivity
  change (#S : ℝ) ≤ B * L
  rcases S.eq_empty_or_nonempty with he | ⟨v, hv⟩
  · rw [he, card_empty, Nat.cast_zero]
    positivity
  have hL₂ : L * L < q := by
    by_cases h : 1 < L
    · have ht := Nat.mul_lt_mul_of_pos_left h (show 0 < L * L by positivity)
      rw [mul_one, ← sq, ← pow_succ] at ht
      simpa only [sq] using ht.trans_le hL
    · have hh := Nat.mul_le_mul (le_of_not_gt h) (le_of_not_gt h)
      omega
  have hv' (j : Fin n) : 1 ≤ row q a v j :=
    (mem_filter.mp ((mem_filter.mp hv).2 j)).2.1
  have h₀ : 0 ∉ S := by
    intro h
    have hh := (mem_filter.mp ((mem_filter.mp h).2 (⟨0, by omega⟩ : Fin n))).2.1
    simp at hh
  have hq' (t : ℕ) (ht : t ∈ insert 0 S) : t < q := by
    rcases mem_insert.mp ht with rfl | h
    · omega
    · exact mem_range.mp (mem_filter.mp h).1
  have hb (t : ℕ) (ht : t ∈ insert 0 S) (j : Fin n) : row q a t j ≤ L := by
    rcases mem_insert.mp ht with rfl | h
    · simp [row]
    · exact (mem_filter.mp ((mem_filter.mp h).2 j)).2.2
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, _, hi⟩ := exists_max_image univ (row q a v) univ_nonempty
  have hsep (t : ℕ) (ht : t ∈ insert 0 S) (u : ℕ) (hu : u ∈ insert 0 S)
      (htu : t < u) : 1 ≤ B * |(row q a t i : ℝ) - row q a u i| := by
    exact separated ha htu (hq' u hu) (abs_nonneg _)
      (dominant hL₂ (hb v (mem_insert_of_mem hv)) (hv' i) (fun j => hi j (mem_univ j))
        (hb t ht) (hb u hu))
  have hp := packing hB (fun t => row q a t i) (fun t ht => hb t ht i) hsep
  rw [card_insert_of_notMem h₀, Nat.cast_add, Nat.cast_one] at hp
  exact (add_le_add_iff_right _).mp hp

end GrossCrossings.Directional.FrobeniusMultiplicity
