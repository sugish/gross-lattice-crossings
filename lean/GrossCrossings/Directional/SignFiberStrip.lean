import GrossCrossings.Directional.StripAlmost
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Prescribed discriminant classes in the cubic strip

The selected rows, congruence and finite sieve deductions in
`paper/directional/pairs/prime-values-status-v09.md`.
The prime trace estimate, level of distribution, linear sieve bounds
and numerical integral enclosures are inputs to the paper argument.
-/

namespace GrossCrossings.Directional.SignFiberStrip

open StripAlmost

variable {r s t M c : ℤ}

/-- Moving the two prime classes when the modulus contains three. -/
def Selected (r t M : ℤ) : Prop :=
  (¬3 ∣ M ∧ Row r t) ∨
  (3 ∣ M ∧ ((r ≡ 19 [ZMOD 288] ∧ t = 1) ∨ (r ≡ 1 [ZMOD 288] ∧ t = -1)))

theorem quotient (h : Selected r t M) :
    G r = 12 * q r ∧ q r ≡ 1 [ZMOD 4] ∧
    r + t ≡ 0 [ZMOD 4] ∧ (3 ∣ M → q r ≡ 1 [ZMOD 3]) := by
  rcases h with ⟨hn, hr⟩ | ⟨_, hr⟩
  · obtain ⟨hg, hq, _⟩ := row_quotient hr
    refine ⟨hg, ?_, ?_, fun hd => (hn hd).elim⟩
    · unfold Int.ModEq at *
      omega
    · rcases hr with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> unfold Int.ModEq at * <;> omega
  have hG : G r ≡ 12 [ZMOD 144] := by
    rcases hr with ⟨e, _⟩ | ⟨e, _⟩
    all_goals
      have em := e.of_dvd (show (144 : ℤ) ∣ 288 by decide)
      exact ((((em.pow 4).mul_left 13).add ((em.pow 2).mul_left 2)).sub
        (Int.ModEq.refl 3)).trans (by decide)
  rcases hr with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> unfold q <;> unfold Int.ModEq at * <;> omega

theorem mod_four (h : Selected r t M) (j : ℤ) : N r t j ≡ 3 [ZMOD 4] := by
  obtain ⟨_, hq, hm, _⟩ := quotient h
  have hu : r + t - 4 * j ≡ 0 [ZMOD 4] := by unfold Int.ModEq at *; omega
  have hv : ((r + t) / 2) ^ 2 ≡ 0 [ZMOD 4] := by
    have he : (r + t) / 2 ≡ 0 [ZMOD 4] ∨ (r + t) / 2 ≡ 2 [ZMOD 4] := by
      unfold Int.ModEq at *
      omega
    rcases he with he | he <;> exact (he.pow 2).trans (by decide)
  exact ((((hq.pow 2).mul_left 3).add (hu.mul hq)).sub hv).trans (by decide)

/-- The residue condition enforces the sieve exclusions at 2, 3 and all
prime divisors of M, including in rows where three does not divide q. -/
theorem primitive {j : ℤ} (h : Selected r t M) (hc : IsCoprime c (4 * M))
    (hs : 4 * M ∣ N r t j - c) : IsCoprime (N r t j) (6 * M) := by
  have hn : IsCoprime (N r t j) (4 * M) := by
    obtain ⟨v, hv⟩ := hs
    rw [show N r t j = c + 4 * M * v by linarith only [hv]]
    exact hc.add_mul_left_left v
  have h₃ : IsCoprime (N r t j) 3 := by
    rcases h with ⟨_, hr⟩ | ⟨hd, _⟩
    · exact (row_discriminant hr j).2.of_isCoprime_of_dvd_right (by decide)
    · exact hn.of_isCoprime_of_dvd_right (dvd_mul_of_dvd_right hd _)
  have h₂ : IsCoprime (N r t j) 2 :=
    hn.of_isCoprime_of_dvd_right (dvd_mul_of_dvd_left (by decide) _)
  rw [show (6 : ℤ) = 2 * 3 by decide]
  exact (h₂.mul_right h₃).mul_right (hn.of_isCoprime_of_dvd_right (dvd_mul_left _ _))

/-- The inverse u comes from a Bézout identity. Division by four
takes place in the integers before reducing modulo M. -/
theorem residue_iff (h : Selected r t M) (hc : c ≡ 3 [ZMOD 4])
    {u v : ℤ} (hb : u * q r + v * M = 1) (j : ℤ) :
    4 * M ∣ N r t j - c ↔ M ∣ j - u * ((N r t 0 - c) / 4) := by
  have hz := Int.mul_ediv_cancel' (hc.trans (mod_four h 0).symm).dvd
  generalize (N r t 0 - c) / 4 = z at hz ⊢
  have he : N r t j - c = 4 * (z - q r * j) := by
    unfold N at hz ⊢
    linear_combination -hz
  constructor
  · rintro ⟨k, hk⟩
    have he' : z - q r * j = M * k := by linarith only [he, hk]
    exact ⟨v * j - u * k, by linear_combination -j * hb - u * he'⟩
  rintro ⟨k, hk⟩
  exact ⟨v * z - q r * k, by linear_combination he - 4 * z * hb - 4 * q r * hk⟩

theorem one_residue (h : Selected r t M) (hc : c ≡ 3 [ZMOD 4])
    (hq : IsCoprime (q r) M) :
    ∃ j₀ : ℤ, ∀ j : ℤ, 4 * M ∣ N r t j - c ↔ M ∣ j - j₀ := by
  obtain ⟨u, v, hb⟩ := hq
  exact ⟨u * ((N r t 0 - c) / 4), residue_iff h hc hb⟩

/-- Periodicity of the extra row and residue restrictions, including
the divisions in q and in the discriminant polynomial. -/
theorem periodic (e : r ≡ s [ZMOD 288 * M]) (j : ℤ) :
    (Selected r t M ↔ Selected s t M) ∧
    (Selected r t M → q r ≡ q s [ZMOD M] ∧ N r t j ≡ N s t j [ZMOD 4 * M]) := by
  have e₁ := e.of_dvd (dvd_mul_right 288 M)
  have hrows : Selected r t M ↔ Selected s t M := by
    unfold Selected Row Int.ModEq
    rw [e₁.eq]
  refine ⟨hrows, fun hr => ?_⟩
  have hs := hrows.mp hr
  have eg : G r ≡ G s [ZMOD 288 * M] :=
    (((e.pow 4).mul_left 13).add ((e.pow 2).mul_left 2)).sub (Int.ModEq.refl 3)
  have eq : q r ≡ q s [ZMOD 4 * M] := by
    obtain ⟨k, hk⟩ := eg.dvd
    rw [(quotient hr).1, (quotient hs).1] at hk
    exact Int.modEq_iff_dvd.mpr ⟨6 * k, by linarith only [hk]⟩
  have ev : (r + t) / 2 ≡ (s + t) / 2 [ZMOD 4 * M] := by
    have er := (quotient hr).2.2.1.eq
    have es := (quotient hs).2.2.1.eq
    obtain ⟨k, hk⟩ := e.dvd
    refine Int.modEq_iff_dvd.mpr ⟨36 * k, ?_⟩
    have hr₂ : r + t = 2 * ((r + t) / 2) := by omega
    have hs₂ : s + t = 2 * ((s + t) / 2) := by omega
    linarith only [hk, hr₂, hs₂]
  have em := e.of_dvd (mul_dvd_mul_right (show (4 : ℤ) ∣ 288 by decide) M)
  exact ⟨eq.of_mul_left 4, (((eq.pow 2).mul_left 3).add
    (((em.add (Int.ModEq.refl t)).sub (Int.ModEq.refl (4 * j))).mul eq)).sub (ev.pow 2)⟩

/-- Exponents in the three nonzero-frequency errors after the extra
square-root Fourier loss. The common saving is 247/5000000. -/
theorem trace_margins {μ : ℝ} (hμ : μ ≤ 4 / 10000) :
    let η : ℝ := 9995 / 10000
    let θ : ℝ := 1036 / 1000
    let σ : ℝ := 1 / 24 - 1 / 60000
    let δ : ℝ := 247 / 5000000
    0 < σ ∧ σ < 1 / 24 ∧ 0 < δ ∧
    μ / 2 + 2 - (η - μ) * σ + δ ≤ 1 + η - μ ∧
    μ / 2 + 5 / 6 + θ * (7 / 6 - σ) + δ ≤ 1 + η - μ ∧
    μ / 2 + θ + 1 / 2 + δ ≤ 1 + η - μ ∧
    9989 / 10000 + 1 / 5000 ≤ η - μ ∧ μ < θ - 1025 / 1000 := by
  dsimp
  repeat' first | constructor | linarith


/-- The logarithmic sieve weight of a distinct selected factor.
Its argument is the logarithm of the factor to base R. -/
noncomputable def charge (x : ℝ) : ℝ :=
  if x < 1025 / 1000 then
    (if x < 9989 / 10000 then 1 else 7) * (1 - x / (1025 / 1000))
  else 0

/-- Select nine factors with multiplicities m. Below the square-discard
cutoff the multiplicity is at most one. In the other range, eight copies
and the ninth factor would exceed the logarithmic size bound. Thus the
charge of the distinct factors covers all nine occurrences. -/
theorem charge_nine {ι : Type*} (s : Finset ι) (x : ι → ℝ) (m : ι → ℕ)
    (hrough : ∀ i ∈ s, (195 : ℝ) / 1000 ≤ x i)
    (hsq : ∀ i ∈ s, x i < 9989 / 10000 → m i ≤ 1)
    (hnine : ∑ i ∈ s, (m i : ℝ) = 9)
    (hsize : ∑ i ∈ s, (m i : ℝ) * x i ≤ 8 + 1 / 2000) :
    9 - 8 / (1025 / 1000) - 1 / 2000 ≤ ∑ i ∈ s, charge (x i) := by
  have hm (i : ι) (hi : i ∈ s) :
      (m i : ℝ) ≤ (if x i < 9989 / 10000 then (1 : ℝ) else 7) := by
    split
    · rename_i h
      exact_mod_cast hsq i hi h
    rename_i h
    have hnon (j : ι) (hj : j ∈ s) :
        0 ≤ (m j : ℝ) * (x j - 195 / 1000) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hrough j hj))
    have hsingle := Finset.single_le_sum hnon hi
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hnine] at hsingle
    have hsmall : m i ≤ 7 := by
      by_contra! hbig
      have hm8 : (8 : ℝ) ≤ m i := by exact_mod_cast hbig
      have hp := mul_nonneg (sub_nonneg.mpr hm8) (sub_nonneg.mpr (le_of_not_gt h))
      linarith only [hsingle, hsize, hp, le_of_not_gt h, hm8]
    exact_mod_cast hsmall
  have hpoint (i : ι) (hi : i ∈ s) :
      (m i : ℝ) - (m i : ℝ) * x i * (1000 / 1025) ≤ charge (x i) := by
    unfold charge
    rw [show (m i : ℝ) - (m i : ℝ) * x i * (1000 / 1025) =
      (m i : ℝ) * (1 - x i / (1025 / 1000)) by ring]
    split
    · exact mul_le_mul_of_nonneg_right (hm i hi) (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
  have h := Finset.sum_le_sum hpoint
  rw [Finset.sum_sub_distrib, hnine, ← Finset.sum_mul] at h
  linarith only [h, hsize]

/-- With 1/2000 slack in each scaled sieve estimate, at least
X/500 in weight survives with at most eight factors. -/
theorem sifted_weight {ι : Type*} (s : Finset ι) (w cost : ι → ℝ) (Ω : ι → ℕ)
    (X : ℝ) (hx : 0 < X) (hc : ∀ i ∈ s, 0 ≤ cost i)
    (hbad : ∀ i ∈ s, 9 ≤ Ω i →
      (9 - 8 / (1025 / 1000) - 1 / 2000) * w i ≤ cost i)
    (hl : (148998 / 100000 - 1 / 2000) * X ≤ ∑ i ∈ s, w i)
    (hu : ∑ i ∈ s, cost i ≤ (177631 / 100000 + 1 / 2000) * X) :
    X / 500 < ∑ i ∈ s with Ω i ≤ 8, w i := by
  let k : ℝ := 9 - 8 / (1025 / 1000) - 1 / 2000
  have h : k * (∑ i ∈ s, w i) ≤ (∑ i ∈ s, cost i) +
      k * (∑ i ∈ s with Ω i ≤ 8, w i) := by
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    by_cases he : Ω i ≤ 8
    · rw [if_pos he]
      exact le_add_of_nonneg_left (hc i hi)
    rw [if_neg he, mul_zero, add_zero]
    exact hbad i hi (by omega)
  dsimp only [k] at h
  linarith only [hl, hu, h, hx]

/-- Finite deduction of the lower count. For each bad value the witness
gives the selected nine factors and their contribution to the cost.
The two estimates hl, hu are the scaled lower and upper sieve inputs. -/
theorem sifted_count {ι : Type*} (s : Finset ι) (w cost : ι → ℝ) (Ω : ι → ℕ)
    (X H : ℝ) (hx : 0 < X) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ H)
    (hc : ∀ i ∈ s, 0 ≤ cost i)
    (hfactors : ∀ i ∈ s, 9 ≤ Ω i →
      ∃ (a : Finset ℕ) (x : ℕ → ℝ) (m : ℕ → ℕ),
        (∀ j ∈ a, 195 / 1000 ≤ x j) ∧
        (∀ j ∈ a, x j < 9989 / 10000 → m j ≤ 1) ∧
        (∑ j ∈ a, (m j : ℝ)) = 9 ∧
        (∑ j ∈ a, (m j : ℝ) * x j) ≤ 8 + 1 / 2000 ∧
        (∑ j ∈ a, charge (x j)) * w i ≤ cost i)
    (hl : (148998 / 100000 - 1 / 2000) * X ≤ ∑ i ∈ s, w i)
    (hu : ∑ i ∈ s, cost i ≤ (177631 / 100000 + 1 / 2000) * X) :
    X / 500 < ((s.filter (fun i => Ω i ≤ 8)).card : ℝ) * H := by
  have hbad (i : ι) (hi : i ∈ s) (hΩ : 9 ≤ Ω i) :
      (9 - 8 / (1025 / 1000) - 1 / 2000) * w i ≤ cost i := by
    obtain ⟨a, x, m, hr, hsq, h9, hsize, hcharge⟩ := hfactors i hi hΩ
    exact (mul_le_mul_of_nonneg_right (charge_nine a x m hr hsq h9 hsize)
      (hw i hi).1).trans hcharge
  apply (sifted_weight s w cost Ω X hx hc hbad hl hu).trans_le
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i hi => (hw i (Finset.mem_filter.mp hi).1).2

/-- A class modulo d for the trace condition and one modulo M for the
requested discriminant give one class modulo M*d. -/
theorem combine {d a b : ℤ} (h : IsCoprime M d) :
    ∃ z : ℤ, ∀ j : ℤ, (M ∣ j - a ∧ d ∣ j - b) ↔ M * d ∣ j - z := by
  obtain ⟨u, v, he⟩ := h
  refine ⟨a * v * d + b * u * M, fun j => ?_⟩
  constructor
  · rintro ⟨⟨l, hl⟩, ⟨k, hk⟩⟩
    exact ⟨v * l + u * k, by linear_combination -j * he + v * d * hl + u * M * hk⟩
  rintro ⟨k, hk⟩
  exact ⟨⟨d * k + (b - a) * u, by linear_combination hk + a * he⟩,
    ⟨M * k + (a - b) * v, by linear_combination hk + b * he⟩⟩

theorem joint_residue {d : ℤ} (h : Selected r t M) (hc : c ≡ 3 [ZMOD 4])
    (hq : IsCoprime (q r) M) (hd : IsCoprime (4 * q r) d) (hmd : IsCoprime M d) :
    ∃ z : ℤ, ∀ j : ℤ, (4 * M ∣ N r t j - c ∧ d ∣ N r t j) ↔ M * d ∣ j - z := by
  obtain ⟨a, ha⟩ := one_residue h hc hq
  obtain ⟨u, v, hb⟩ := hd
  have hd' (j : ℤ) : d ∣ N r t j ↔ d ∣ j - u * N r t 0 := by
    have he : N r t j = N r t 0 - 4 * q r * j := by unfold N; ring
    rw [he]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨v * j - u * k, by linear_combination -j * hb - u * hk⟩
    rintro ⟨k, hk⟩
    exact ⟨v * N r t 0 - 4 * q r * k, by
      linear_combination -(N r t 0) * hb - 4 * q r * hk⟩
  obtain ⟨z, hz⟩ := combine (a := a) (b := u * N r t 0) hmd
  exact ⟨z, fun j => by rw [ha, hd', hz]⟩

end GrossCrossings.Directional.SignFiberStrip
