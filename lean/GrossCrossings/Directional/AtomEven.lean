import GrossCrossings.Directional.AtomRoot
import Mathlib.Tactic.FieldSimp

/-!
# Maximum centered lifts for the rows d = 4q and d = 5q

The local restrictions on the absolute lift T in these two rows are
respectively 2 ∣ T and 5 ∣ T.  Write T = W y.  In both rows y² = -p/6
modulo q.  Its centered absolute root n runs through the positive half
interval.  The largest lift is 2(q-n) in the first row and 5n in the second.
-/

namespace GrossCrossings.Directional.AtomEven

open GrossCrossings.Directional.AtomRoot

variable {q : ℕ} [Fact q.Prime]

/-- The coefficient after dividing the lift by W. -/
def coeff (q : ℕ) [Fact q.Prime] : ZMod q := -(6 : ZMod q)⁻¹

/-- The local square condition is exactly the one for -6p. -/
theorem allowed_coeff (h6 : (6 : ZMod q) ≠ 0) :
    allowed (coeff q) = allowed (-6 : ZMod q) := by
  ext p
  rw [mem_allowed, mem_allowed]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨r, hr⟩
    refine ⟨6 * r, ?_⟩
    calc
      _ = 6 * 6 * (coeff q * p) := by unfold coeff; field_simp
      _ = _ := by rw [hr]; ring
  · rintro ⟨r, hr⟩
    refine ⟨r / 6, ?_⟩
    calc
      _ = (-6 * p) / 6 ^ 2 := by unfold coeff; field_simp
      _ = _ := by rw [hr, div_mul_div_comm, sq (6 : ZMod q)]

private theorem numeral_ne_zero {n : ℕ} (hn : 0 < n) (hlt : n < q) :
    (n : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hn hlt

private theorem six_ne_zero (hq : 6 < q) : (6 : ZMod q) ≠ 0 := by
  exact_mod_cast numeral_ne_zero (by decide : 0 < 6) hq

/-- Local candidates after imposing the conditions modulo c and q.
The inequality includes the midpoint, which cannot be a nonzero root modulo q. -/
def candidates (c W b : ℕ) (p : ZMod q) : Set ℕ :=
  {t | 2 * t ≤ c * q ∧ W ∣ t ∧ (t : ZMod q) ^ 2 = -4 * (b : ZMod q) * p}

private theorem scaled_square {c W b : ℕ} (hb : 24 * b = c * q + W ^ 2)
    (h6 : (6 : ZMod q) ≠ 0) (hw : (W : ZMod q) ≠ 0) (p : ZMod q) (y : ℕ) :
    ((W * y : ℕ) : ZMod q) ^ 2 = -4 * (b : ZMod q) * p ↔
      (y : ZMod q) ^ 2 = coeff q * p := by
  have he := congrArg (fun n : ℕ => (n : ZMod q)) hb
  push_cast at he
  rw [ZMod.natCast_self, mul_zero, zero_add] at he
  have h : (W : ZMod q) ^ 2 * coeff q = -4 * (b : ZMod q) := by
    rw [← he, coeff]
    field_simp
    ring
  rw [Nat.cast_mul, mul_pow, ← h, mul_assoc, mul_right_inj' (pow_ne_zero _ hw)]

private theorem root_pair (hq : q % 2 = 1) (h6 : (6 : ZMod q) ≠ 0)
    {p : ZMod q} (hp : p ∈ allowed (-6 : ZMod q)) {y : ℕ} (hy : y ≤ q) :
    (y : ZMod q) ^ 2 = coeff q * p ↔
      y = center (coeff q) p ∨ y = q - center (coeff q) p := by
  rw [← allowed_coeff h6] at hp
  have hc : coeff q ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h6)
  obtain ⟨⟨hl,hu⟩,he⟩ := center_spec hq hc hp
  have ht : center (coeff q) p < q := by omega
  have hs : ((q - center (coeff q) p : ℕ) : ZMod q) = -(center (coeff q) p : ZMod q) := by
    rw [Nat.cast_sub ht.le, ZMod.natCast_self, zero_sub]
  constructor
  · intro h
    have hy' : y < q := by
      apply lt_of_le_of_ne hy
      rintro rfl
      rw [ZMod.natCast_self, sq, mul_zero] at h
      exact mul_ne_zero hc (mem_allowed.mp hp).1 h.symm
    rw [← he, sq_eq_sq_iff_eq_or_eq_neg, ← hs] at h
    rcases h with h|h
    · left
      simpa only [ZMod.val_natCast_of_lt hy', ZMod.val_natCast_of_lt ht] using
        congrArg ZMod.val h
    · right
      have hlt : q - center (coeff q) p < q := by omega
      simpa only [ZMod.val_natCast_of_lt hy', ZMod.val_natCast_of_lt hlt] using
        congrArg ZMod.val h
  · rintro (rfl|rfl)
    · exact he
    · rw [hs, neg_sq, he]

private theorem candidates_iff {c W b : ℕ} (hq : q % 2 = 1)
    (h6 : (6 : ZMod q) ≠ 0) (hw : (W : ZMod q) ≠ 0)
    (hb : 24 * b = c * q + W ^ 2) (hbnd : ∀ y, 2 * (W * y) ≤ c * q → y ≤ q)
    {p : ZMod q} (hp : p ∈ allowed (-6 : ZMod q)) (t : ℕ) :
    t ∈ candidates c W b p ↔ 2 * t ≤ c * q ∧
      (t = W * center (coeff q) p ∨ t = W * (q - center (coeff q) p)) := by
  constructor
  · rintro ⟨ht, ⟨y,rfl⟩, hs⟩
    rw [scaled_square hb h6 hw, root_pair hq h6 hp (hbnd y ht)] at hs
    exact ⟨ht, hs.imp (congrArg (W * ·)) (congrArg (W * ·))⟩
  · have aux : ∀ y, 2 * (W * y) ≤ c * q →
        (y = center (coeff q) p ∨ y = q - center (coeff q) p) →
        W * y ∈ candidates c W b p := by
      intro y ht hy
      exact ⟨ht, dvd_mul_right W y, (scaled_square hb h6 hw p y).mpr
        ((root_pair hq h6 hp (hbnd y ht)).mpr hy)⟩
    rintro ⟨ht, rfl|rfl⟩
    · exact aux _ ht (.inl rfl)
    · exact aux _ ht (.inr rfl)

private theorem root_bijOn (hq : q % 2 = 1) (h6 : (6 : ZMod q) ≠ 0) :
    Set.BijOn (center (coeff q)) (↑(allowed (-6 : ZMod q)) : Set (ZMod q))
      (Set.Ioc 0 ((q - 1) / 2)) := by
  rw [← allowed_coeff h6]
  exact center_bijOn hq (neg_ne_zero.mpr (inv_ne_zero h6))

noncomputable def evenMax (p : ZMod q) : ℕ := 2 * (q - center (coeff q) p)

noncomputable def fiveMax (p : ZMod q) : ℕ := 5 * center (coeff q) p

/-- The two possible absolute lifts for d = 4q, W = 2. -/
theorem even_candidates (hq : q % 24 = 17) {p : ZMod q}
    (hp : p ∈ allowed (-6 : ZMod q)) :
    candidates 4 2 ((q + 1) / 6) p = {2 * center (coeff q) p, evenMax p} := by
  have h6 := six_ne_zero (show 6 < q by omega)
  have hodd : q % 2 = 1 := by omega
  obtain ⟨hl, hu⟩ := (root_bijOn hodd h6).mapsTo hp
  ext t
  rw [candidates_iff hodd h6 (numeral_ne_zero (by decide) (by omega))
    (by norm_num; omega) (by intros; omega) hp]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, evenMax]
  omega

/-- The unique absolute lift for d = 5q, W = 5. -/
theorem five_candidates (hq : q % 24 = 19) {p : ZMod q}
    (hp : p ∈ allowed (-6 : ZMod q)) :
    candidates 5 5 ((5 * q + 25) / 24) p = {fiveMax p} := by
  have h6 := six_ne_zero (show 6 < q by omega)
  have hodd : q % 2 = 1 := by omega
  obtain ⟨hl, hu⟩ := (root_bijOn hodd h6).mapsTo hp
  ext t
  rw [candidates_iff hodd h6 (numeral_ne_zero (by decide) (by omega))
    (by norm_num; omega) (by intros; omega) hp]
  simp only [Set.mem_singleton_iff, fiveMax]
  omega

theorem even_isGreatest (hq : q % 24 = 17) {p : ZMod q}
    (hp : p ∈ allowed (-6 : ZMod q)) :
    IsGreatest (candidates 4 2 ((q + 1) / 6) p) (evenMax p) := by
  rw [even_candidates hq hp]
  obtain ⟨hl, hu⟩ := (root_bijOn (q := q) (by omega) (six_ne_zero (by omega))).mapsTo hp
  refine ⟨by simp, ?_⟩
  intro t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, evenMax] at ht
  unfold evenMax
  omega

theorem five_isGreatest (hq : q % 24 = 19) {p : ZMod q}
    (hp : p ∈ allowed (-6 : ZMod q)) :
    IsGreatest (candidates 5 5 ((5 * q + 25) / 24) p) (fiveMax p) := by
  rw [five_candidates hq hp]
  exact isGreatest_singleton

/-- The maximum visits each even integer strictly between q and 2q once. -/
theorem even_bijOn (hq : q % 24 = 17) :
    Set.BijOn (evenMax (q := q)) (↑(allowed (-6 : ZMod q)) : Set (ZMod q))
      {t | q < t ∧ t < 2 * q ∧ 2 ∣ t} := by
  have h : Set.BijOn (fun n => 2 * (q - n)) (Set.Ioc 0 ((q - 1) / 2))
      {t | q < t ∧ t < 2 * q ∧ 2 ∣ t} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro n ⟨hl, hu⟩
      dsimp only [Set.mem_ofPred_eq]
      exact ⟨by omega, by omega, by omega⟩
    · rintro n ⟨hn, hn'⟩ m ⟨hm, hm'⟩ he
      dsimp only at he
      omega
    · rintro t ⟨hl, hu, hd⟩
      exact ⟨q - t / 2, ⟨by omega, by omega⟩, by dsimp only; omega⟩
  exact h.comp (root_bijOn (q := q) (by omega) (six_ne_zero (by omega)))

/-- The maximum visits each positive multiple of 5 below 5q/2 once. -/
theorem five_bijOn (hq : q % 24 = 19) :
    Set.BijOn (fiveMax (q := q)) (↑(allowed (-6 : ZMod q)) : Set (ZMod q))
      {t | 0 < t ∧ 2 * t < 5 * q ∧ 5 ∣ t} := by
  have h : Set.BijOn (fun n => 5 * n) (Set.Ioc 0 ((q - 1) / 2))
      {t | 0 < t ∧ 2 * t < 5 * q ∧ 5 ∣ t} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro n ⟨hl, hu⟩
      dsimp only [Set.mem_ofPred_eq]
      exact ⟨by omega, by omega, by omega⟩
    · rintro n ⟨hn, hn'⟩ m ⟨hm, hm'⟩ he
      dsimp only at he
      omega
    · rintro t ⟨hl, hu, hd⟩
      exact ⟨t / 5, ⟨by omega, by omega⟩, by dsimp only; omega⟩
  exact h.comp (root_bijOn (q := q) (by omega) (six_ne_zero (by omega)))

end GrossCrossings.Directional.AtomEven
