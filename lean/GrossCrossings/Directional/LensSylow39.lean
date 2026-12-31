import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ENat.Basic

/-!
# Arithmetic of the difference-cover test for lens spaces

For arbitrary prime powers we determine the first positive shift whose
binomial coefficient is nonzero modulo the order. The obstruction to
finding such a shift through `m` is exactly a prime order and a power
of that same prime at `m + 1`. No oddness hypothesis is needed.
-/

namespace GrossCrossings.Directional.LensSylow39

variable {p a u m ℓ N : ℕ}

private theorem val_lt [Fact p.Prime] (h : 0 < ℓ) (hle : ℓ < p ^ u) :
    padicValNat p ℓ < u := by
  by_contra! hv
  exact hle.not_ge (Nat.le_of_dvd h ((padicValNat_dvd_iff_le h.ne').mpr hv))

private theorem val_add_small [Fact p.Prime] (h : 0 < ℓ)
    (hle : ℓ < p ^ padicValNat p (m + 1)) :
    padicValNat p (m + 1 + ℓ) = padicValNat p ℓ := by
  have hv := val_lt h hle
  have he (i : ℕ) (hi : i ≤ padicValNat p (m + 1)) :
      i ≤ padicValNat p (m + 1 + ℓ) ↔ i ≤ padicValNat p ℓ := by
    rw [← padicValNat_dvd_iff_le (show m + 1 + ℓ ≠ 0 by omega),
      ← padicValNat_dvd_iff_le h.ne']
    exact Nat.dvd_add_right ((padicValNat_dvd_iff_le (Nat.succ_ne_zero m)).mpr hi)
  have h₀ := he _ hv.le
  have h₁ := he (padicValNat p ℓ + 1) hv
  omega

/-- Exact valuation through the first positive shift with coefficient prime to `p`. -/
theorem shifted_val (hp : p.Prime) (h : 0 < ℓ) (hle : ℓ ≤ p ^ padicValNat p (m + 1)) :
    padicValNat p ((m + ℓ).choose m) + padicValNat p ℓ = padicValNat p (m + 1) := by
  let : Fact p.Prime := ⟨hp⟩
  induction ℓ with
  | zero => omega
  | succ ℓ ih =>
    have key := Nat.choose_mul_succ_eq (m + ℓ) m
    rw [show m + ℓ + 1 - m = ℓ + 1 by omega, Nat.add_assoc m ℓ 1] at key
    have v := congrArg (padicValNat p) key
    rw [padicValNat.mul (Nat.choose_ne_zero (by omega)) (by omega),
      padicValNat.mul (Nat.choose_ne_zero (by omega)) (by omega)] at v
    rw [← v]
    by_cases hz : ℓ = 0
    · simp [hz]
    rw [show m + (ℓ + 1) = m + 1 + ℓ by omega, val_add_small (by omega) hle]
    exact ih (by omega) (by omega)

/-- The first positive shift giving a nonzero coefficient modulo a prime power. -/
theorem least_prime_power (hp : p.Prime) (ha : 0 < a) (m : ℕ) :
    IsLeast {ℓ : ℕ | 0 < ℓ ∧ ¬p ^ a ∣ (m + ℓ).choose m}
      (p ^ (padicValNat p (m + 1) + 1 - a)) := by
  let : Fact p.Prime := ⟨hp⟩
  let b := padicValNat p (m + 1) + 1 - a
  have hb : b ≤ padicValNat p (m + 1) := by unfold b; omega
  have hl : p ^ b ≤ p ^ padicValNat p (m + 1) := Nat.pow_le_pow_right hp.pos hb
  have hpos : 0 < p ^ b := pow_pos hp.pos _
  constructor
  · refine ⟨hpos, ?_⟩
    have hval := shifted_val hp hpos hl
    rw [padicValNat.prime_pow] at hval
    intro hd
    have hdiv := (padicValNat_dvd_iff_le (Nat.choose_ne_zero (by omega))).mp hd
    unfold b at *
    omega
  · intro ℓ hℓ
    obtain ⟨hpos', hdiv⟩ := hℓ
    by_contra! hlt
    have hval := shifted_val hp hpos' (hlt.le.trans hl)
    have hsmall := val_lt hpos' hlt
    apply hdiv
    apply (padicValNat_dvd_iff_le (Nat.choose_ne_zero (by omega))).mpr
    unfold b at *
    omega

/-- The one-carry witness in the prime-power boundary case. -/
theorem one_carry (hp : p.Prime) (hm : m + 1 = p ^ (u + 1)) :
    0 < p ^ u ∧ p ^ u ≤ m ∧ padicValNat p ((m + p ^ u).choose m) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hpos := pow_pos hp.pos u
  have hv : padicValNat p (m + 1) = u + 1 := by rw [hm, padicValNat.prime_pow]
  have hlt : p ^ u < p ^ (u + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hs := shifted_val (m := m) hp hpos (by rw [hv]; exact hlt.le)
  rw [hv, padicValNat.prime_pow] at hs
  exact ⟨hpos, by omega, by omega⟩

/-- Away from the prime-order exception the first witness is a power of `p`
dividing `m + 1`. -/
theorem no_carry (hp : p.Prime) (hm : ¬∃ u : ℕ, m + 1 = p ^ u) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ ℓ ≤ m ∧ ℓ ∣ m + 1 ∧ ¬p ∣ (m + ℓ).choose m := by
  let : Fact p.Prime := ⟨hp⟩
  have hw := (least_prime_power hp (by decide : 0 < 1) m).1
  simp only [Nat.add_sub_cancel, pow_one, Set.mem_ofPred_eq] at hw
  have hd : p ^ padicValNat p (m + 1) ∣ m + 1 := pow_padicValNat_dvd
  have hle := Nat.le_of_dvd (Nat.succ_pos _) hd
  have hne : m + 1 ≠ p ^ padicValNat p (m + 1) := fun e => hm ⟨_, e⟩
  exact ⟨_, hw.1, by omega, hd, hw.2⟩

/-- All positive tests through `m` vanish only for prime order at the matching
prime-power boundary, and conversely. -/
theorem all_dvd_iff (hN : 1 < N) (hm : 0 < m) :
    (∀ ℓ : ℕ, 0 < ℓ → ℓ ≤ m → N ∣ (m + ℓ).choose m) ↔
      N.Prime ∧ ∃ u : ℕ, 0 < u ∧ m + 1 = N ^ u := by
  constructor
  · intro h
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hN.ne'
    have hn := h 1 Nat.one_pos hm
    rw [Nat.choose_succ_self_right] at hn
    have he : ∃ u : ℕ, m + 1 = p ^ u := by
      by_contra hbad
      obtain ⟨ℓ, hpos, hle, -, hnd⟩ := no_carry hp hbad
      exact hnd (hd.trans (h ℓ hpos hle))
    obtain ⟨u, hu⟩ := he
    cases u with
    | zero => simp at hu; omega
    | succ u =>
      rw [hu] at hn
      obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp).mp hn
      obtain ⟨hpos, hle, hval⟩ := one_carry hp hu
      have hx := h _ hpos hle
      rw [ha] at hx
      let : Fact p.Prime := ⟨hp⟩
      have hle' := (padicValNat_dvd_iff_le (Nat.choose_ne_zero (by omega))).mp hx
      have ha0 : a ≠ 0 := by
        intro hz
        rw [hz, pow_zero] at ha
        omega
      rw [show a = 1 by omega, pow_one] at ha
      rw [ha]
      exact ⟨hp, u + 1, Nat.succ_pos _, hu⟩
  · rintro ⟨hp, u, -, hu⟩ ℓ hpos hle
    let : Fact N.Prime := ⟨hp⟩
    have hv : padicValNat N (m + 1) = u := by rw [hu, padicValNat.prime_pow]
    have hlt : ℓ < N ^ u := by omega
    have hx := shifted_val (m := m) hp hpos (by rw [hv]; exact hlt.le)
    have hy := val_lt hpos hlt
    exact dvd_of_one_le_padicValNat (by omega)

theorem witness_iff (hN : 1 < N) (hm : 0 < m) :
    (∃ ℓ : ℕ, 0 < ℓ ∧ ℓ ≤ m ∧ ¬N ∣ (m + ℓ).choose m) ↔
      ¬(N.Prime ∧ ∃ u : ℕ, 0 < u ∧ m + 1 = N ^ u) := by
  rw [← all_dvd_iff hN hm]
  push Not
  rfl

/-- The first nonzero test modulo a prime power divides `m+1`. -/
theorem first_dvd (hp : p.Prime) (ha : 0 < a) (m : ℕ) :
    p ^ (padicValNat p (m + 1) + 1 - a) ∣ m + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  exact (padicValNat_dvd_iff_le (show m + 1 ≠ 0 by omega)).mpr (by omega)

/-- A coefficient in the comparison range is available exactly outside the
exceptional prime orders. The test includes shift zero for the baseline. -/
def CoefficientBound (N m b : ℕ) (D : ℕ∞) : Prop :=
  ∀ ℓ : ℕ, ℓ ≤ m → ¬N ∣ (m + ℓ).choose m → ((b + 2 * ℓ : ℕ) : ℕ∞) ≤ D

variable {b : ℕ}

/-- The comparison threshold is crossed by at least one extra degree. -/
theorem above_threshold (hN : 1 < N) (hm : 0 < m) {D : ℕ∞}
    (hcoeff : CoefficientBound N m b D)
    (hgood : ¬(N.Prime ∧ ∃ u : ℕ, 0 < u ∧ m + 1 = N ^ u)) :
    ((b + 2 : ℕ) : ℕ∞) ≤ D := by
  obtain ⟨ℓ, hpos, hle, hnd⟩ := (witness_iff hN hm).mpr hgood
  exact (ENat.natCast_le_natCast.mpr (by omega)).trans (hcoeff ℓ hle hnd)

/-- The numerical part of the diagonal comparison. The only possible strict
gap is exactly one, starting at the baseline, at a prime-order exception.
The hypotheses are the comparison and coefficient bound of
`lens-diagonal-v38.md`, with `b = (r-1)*(2*m+1)` in that application. -/
theorem diagonal_exception (hN : 1 < N) (hm : 0 < m) {D T : ℕ∞}
    (hcoeff : CoefficientBound N m b D)
    (hDT : D ≤ T) (hT : T ≤ max D ((b + 1 : ℕ) : ℕ∞)) (hgap : D ≠ T) :
    N.Prime ∧ (∃ u : ℕ, 0 < u ∧ m + 1 = N ^ u) ∧
      D = (b : ℕ∞) ∧ T = ((b + 1 : ℕ) : ℕ∞) := by
  have hlt := lt_of_le_of_ne hDT hgap
  have hu := (le_max_iff.mp hT).resolve_left hlt.not_ge
  have hbase : (b : ℕ∞) ≤ D := by
    have hnd : ¬N ∣ (m + 0).choose m := by
      simp only [Nat.add_zero, Nat.choose_self, Nat.dvd_one]
      omega
    simpa using hcoeff 0 (Nat.zero_le m) hnd
  have hb : D = (b : ℕ∞) := by
    have h := hlt.trans_le hu
    rw [Nat.cast_add, Nat.cast_one, ENat.lt_natCast_add_one_iff] at h
    exact le_antisymm h hbase
  have hex : N.Prime ∧ ∃ u : ℕ, 0 < u ∧ m + 1 = N ^ u := by
    by_contra he
    have h := above_threshold hN hm hcoeff he
    rw [hb, ENat.natCast_le_natCast] at h
    omega
  obtain ⟨t, ht, ht'⟩ := ENat.le_natCast_iff.mp hu
  rw [ht, hb, ENat.natCast_lt_natCast] at hlt
  exact ⟨hex.1, hex.2, hb, ht.trans (congrArg Nat.cast (by omega))⟩

private theorem threshold_ext {A B : ℕ∞} (ha : ((b + 1 : ℕ) : ℕ∞) < A)
    (h : ∀ j : ℕ, b < j → (A ≤ ↑j ↔ B ≤ ↑j)) : A = B := by
  have hb : ((b + 1 : ℕ) : ℕ∞) < B :=
    lt_of_not_ge fun e => ha.not_ge ((h _ (Nat.lt_succ_self b)).mpr e)
  apply le_antisymm
  · by_cases htop : B = ⊤
    · rw [htop]
      exact le_top
    obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp htop
    exact (h n ((Nat.lt_succ_self b).trans (ENat.natCast_lt_natCast.mp hb))).mpr le_rfl
  · by_cases htop : A = ⊤
    · rw [htop]
      exact le_top
    obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp htop
    exact (h n ((Nat.lt_succ_self b).trans (ENat.natCast_lt_natCast.mp ha))).mp le_rfl

/-- The arithmetic assembly of the Sylow formula in
`lens-sylow-sequential-v37.md`. The geometric inputs are explicit.
`D` and `T` are functions of the order with the dimension and number of
inputs held fixed, and `b = (r-1)*(2*m+1)` in the application.
Only the coefficient test at the full order is needed. -/
theorem sylow_max (hN : 1 < N) (hm : 0 < m) (D T : ℕ → ℕ∞)
    (hcoeff : CoefficientBound N m b (D N))
    (hcompare : ∀ M : ℕ, 1 < M → ∀ j : ℕ, b < j → (D M ≤ ↑j ↔ T M ≤ ↑j))
    (hdetect : ∀ j : ℕ, b < j → (D N ≤ ↑j ↔
      ∀ p ∈ N.primeFactors, D (p ^ N.factorization p) ≤ ↑j)) :
    T N = N.primeFactors.sup (fun p => T (p ^ N.factorization p)) := by
  by_cases hp : N.Prime
  · let : Fact N.Prime := ⟨hp⟩
    rw [hp.primeFactors, Finset.sup_singleton, Nat.factorization_def N hp,
      padicValNat_self, pow_one]
  have hD := above_threshold hN hm hcoeff (fun h => hp h.1)
  have hT : ((b + 1 : ℕ) : ℕ∞) < T N := by
    have hlt : ((b + 1 : ℕ) : ℕ∞) < D N :=
      (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self (b + 1))).trans_le hD
    exact lt_of_not_ge fun h => hlt.not_ge ((hcompare N hN _ (Nat.lt_succ_self b)).mpr h)
  apply threshold_ext hT
  intro j hj
  rw [← hcompare N hN j hj, hdetect j hj, Finset.sup_le_iff]
  refine forall_congr' fun p => forall_congr' fun hmem => ?_
  obtain ⟨hprime, hdiv, hzero⟩ := Nat.mem_primeFactors.mp hmem
  have hpos : 0 < N.factorization p := (hprime.dvd_iff_one_le_factorization hzero).mp hdiv
  have hpow : 1 < p ^ N.factorization p := one_lt_pow₀ hprime.one_lt hpos.ne'
  exact hcompare _ hpow j hj

#print axioms least_prime_power
#print axioms all_dvd_iff
#print axioms witness_iff
#print axioms diagonal_exception
#print axioms sylow_max

end GrossCrossings.Directional.LensSylow39
