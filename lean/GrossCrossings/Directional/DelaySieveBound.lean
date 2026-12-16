import GrossCrossings.Directional.DelaySieveMass
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# The arithmetic bound in the conditional Selberg inequality

The congruence modulus d may have repeated prime factors. The finite
identity for its squarefree divisors controls the loss in each slice of
the transformed weights. The final estimate takes the separate period
identity as a hypothesis.
-/

namespace GrossCrossings.Directional
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

/-- The local factor d / φ(d). -/
def sieveV (d : ℕ) : ℝ := (d:ℝ) / d.totient

private theorem squarefree_prime_product (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hp := hs a (mem_insert_self ..)
    have hs' (p) (h : p ∈ s) := hs p (mem_insert_of_mem h)
    have hc : a.Coprime (∏ p ∈ s, p) := by
      rw [hp.coprime_iff_not_dvd,hp.prime.dvd_finsetProd_iff]
      rintro ⟨p,hp',hd⟩
      have he := ((hs' p hp').dvd_iff_eq hp.ne_one).mp hd
      exact ha (he.symm ▸ hp')
    rw [prod_insert ha,Nat.squarefree_mul hc]
    exact ⟨hp.squarefree,ih hs'⟩

/-- Repeated prime factors of d do not alter the divisor mass when
the sum is restricted to squarefree divisors. -/
theorem squarefree_divisor_mass {d : ℕ} (hd : d ≠ 0) :
    (∑ c ∈ d.divisors with Squarefree c, 1 / (c.totient : ℝ)) = sieveV d := by
  let r := ∏ p ∈ d.primeFactors, p
  have hs : Squarefree r := squarefree_prime_product _ fun _ h => Nat.prime_of_mem_primeFactors h
  have hr : r ∣ d := Nat.prod_primeFactors_dvd d
  have hdiv : d.divisors.filter Squarefree = r.divisors := by
    ext c
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hc,_⟩,hcs⟩
      have h : (∏ p ∈ c.primeFactors, p) ∣ r :=
        prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hc hd)
      exact ⟨by rwa [Nat.prod_primeFactors_of_squarefree hcs] at h,hs.ne_zero⟩
    · rintro ⟨h,_⟩
      exact ⟨⟨h.trans hr,hd⟩,hs.squarefree_of_dvd h⟩
  rw [hdiv,sieve_divisor_mass hs]
  have hf : r.totient = ∏ p ∈ d.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul r,
      show r.primeFactors = d.primeFactors from Nat.primeFactors_prod_primeFactors d]
    change (r / r) * _ = _
    rw [Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero),one_mul]
  have he : r * d.totient = d * r.totient := by
    rw [hf,mul_comm r]
    exact Nat.totient_mul_prod_primeFactors d
  unfold sieveV
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero)).ne') (Nat.cast_ne_zero.mpr
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd)).ne')]
  exact_mod_cast he

theorem sieveV_mono {b d : ℕ} (hd : d ≠ 0) (hb : b ∣ d) :
    sieveV b ≤ sieveV d := by
  rw [← squarefree_divisor_mass (ne_zero_of_dvd_ne_zero hd hb),← squarefree_divisor_mass hd]
  apply sum_le_sum_of_subset_of_nonneg
  · intro c hc
    obtain ⟨hcd,hs⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hcd).trans hb,hd⟩,hs⟩
  intro c _ _
  positivity

/-- The transformed coefficient yₘ. -/
def sieveY (Z W n : ℕ) : ℝ :=
  if n ∈ sieveSupport Z ∧ n.Coprime W
  then (μ n : ℝ) / ((n.totient : ℝ) * coprimeSieveMass Z W)
  else 0

/-- The b-slice coefficient of frequency k. -/
def sieveSlice (Z W d b k : ℕ) : ℝ :=
  (b:ℝ) * ∑ c ∈ d.divisors, (μ c : ℝ) * sieveY Z W (b*k*c)

theorem coprimeSieveMass_pos {Z : ℕ} (hZ : 0 < Z) (W : ℕ) :
    0 < coprimeSieveMass Z W := by
  unfold coprimeSieveMass
  apply sum_pos' (fun _ _ => by positivity)
  refine ⟨1,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.succ_lt_succ hZ),
    squarefree_one⟩,Nat.coprime_one_left W⟩,?_⟩
  simp

private theorem totient_cast_pos {n : ℕ} (hn : n ≠ 0) :
    0 < (n.totient : ℝ) := by
  exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)

theorem sieveSlice_zero {Z W d b k : ℕ}
    (h : ¬(k ∈ sieveSupport Z ∧ k.Coprime W)) :
    sieveSlice Z W d b k = 0 := by
  unfold sieveSlice
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro c _
  unfold sieveY
  rw [if_neg, mul_zero]
  rintro ⟨hs,hc⟩
  have hd : k ∣ b*k*c := dvd_mul_of_dvd_left (dvd_mul_left k b) c
  obtain ⟨hz,hq⟩ := mem_filter.mp hs
  apply h
  exact ⟨mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (Nat.le_of_dvd
    (Nat.pos_of_ne_zero hq.ne_zero) hd) (mem_range.mp hz)),hq.squarefree_of_dvd hd⟩,
      hc.of_dvd_left hd⟩

private theorem sieveY_term_bound {Z b k c : ℕ} (W : ℕ) (hZ : 0 < Z)
    (hb : b ≠ 0) (hk : k ≠ 0) (hc : c ≠ 0) :
    |(μ c : ℝ) * sieveY Z W (b*k*c)| ≤
      (1 / (c.totient : ℝ)) * (1 / (b.totient * (k.totient : ℝ) * coprimeSieveMass Z W)) := by
  have hg := coprimeSieveMass_pos hZ W
  unfold sieveY
  split
  · have hμ (m : ℕ) : |(μ m : ℝ)| ≤ 1 := by
      exact_mod_cast (abs_moebius_le_one (n := m))
    have hφ : (b.totient : ℝ) * k.totient * c.totient ≤ (b*k*c).totient := by
      exact_mod_cast (Nat.mul_le_mul_right c.totient (Nat.totient_super_multiplicative b k)).trans
        (Nat.totient_super_multiplicative (b*k) c)
    have h1 := totient_cast_pos hb
    have h2 := totient_cast_pos hk
    have h3 := totient_cast_pos hc
    rw [abs_mul,abs_div,abs_of_nonneg (by positivity : 0 ≤ ((b*k*c).totient : ℝ) *
      coprimeSieveMass Z W)]
    calc
      _ ≤ 1 * (1 / ((b.totient : ℝ)*k.totient*c.totient*coprimeSieveMass Z W)) := by
        gcongr
        · exact hμ _
        · exact hμ _
      _ = _ := by rw [one_mul,div_mul_div_comm,one_mul]; congr 1; ring
  · rw [mul_zero,abs_zero]
    positivity

/-- The loss from a b-slice is at most V(d)², including when d
has prime powers. -/
theorem sieveSlice_bound {Z d b k : ℕ} (W : ℕ) (hZ : 0 < Z)
    (hd : d ≠ 0) (hb : b ∣ d) (hk : k ≠ 0) :
    |sieveSlice Z W d b k| ≤ sieveV d ^ 2 / (k.totient * coprimeSieveMass Z W) := by
  have hg := coprimeSieveMass_pos hZ W
  have hf : (∑ c ∈ d.divisors with Squarefree c, (μ c:ℝ) * sieveY Z W (b*k*c)) =
      ∑ c ∈ d.divisors, (μ c:ℝ) * sieveY Z W (b*k*c) := by
    apply sum_filter_of_ne
    intro c _ h
    by_contra h'
    exact h (by rw [moebius_eq_zero_of_not_squarefree h',Int.cast_zero,zero_mul])
  unfold sieveSlice
  rw [← hf,abs_mul,Nat.abs_cast]
  calc
    _ ≤ (b:ℝ) * ∑ c ∈ d.divisors with Squarefree c, |(μ c:ℝ) * sieveY Z W (b*k*c)| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)
    _ ≤ (b:ℝ) * ∑ c ∈ d.divisors with Squarefree c,
        (1 / (c.totient:ℝ)) * (1 / (b.totient * (k.totient:ℝ) * coprimeSieveMass Z W)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun c hc =>
        sieveY_term_bound W hZ (ne_zero_of_dvd_ne_zero hd hb) hk
          (mem_filter.mp hc).2.ne_zero) (by positivity)
    _ = sieveV b * sieveV d / (k.totient * coprimeSieveMass Z W) := by
      rw [← sum_mul,squarefree_divisor_mass hd]
      unfold sieveV
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ ≤ _ := by
      have hv : 0 ≤ sieveV d := by unfold sieveV; positivity
      rw [sq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (sieveV_mono hd hb) hv)
        (by positivity)

/-- Bound the diagonal frequency sum on *any* finite set of frequencies.
Only squarefree frequencies up to Z and coprime to W can contribute. -/
theorem sieveSlice_square_bound {Z d b : ℕ} (W : ℕ) (hZ : 0 < Z)
    (hd : d ≠ 0) (hb : b ∣ d) (K : Finset ℕ) :
    (∑ k ∈ K, (k.totient:ℝ) * sieveSlice Z W d b k ^ 2) ≤
      sieveV d ^ 4 / coprimeSieveMass Z W := by
  let A := (sieveSupport Z).filter (fun k => k.Coprime W)
  let G := coprimeSieveMass Z W
  let u (k : ℕ) := (k.totient:ℝ) * sieveSlice Z W d b k ^ 2
  have hg : 0 < G := coprimeSieveMass_pos hZ W
  have hf : (∑ k ∈ K with k ∈ A, u k) = ∑ k ∈ K, u k := by
    apply sum_filter_of_ne
    intro k _ h
    by_contra hn
    have h0 : ¬(k ∈ sieveSupport Z ∧ k.Coprime W) := fun h => hn (mem_filter.mpr h)
    exact h (by simp [u,sieveSlice_zero h0])
  calc
    _ = ∑ k ∈ K with k ∈ A, u k := hf.symm
    _ ≤ ∑ k ∈ A, u k := by
      apply sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
      intro k _ _
      unfold u
      positivity
    _ ≤ ∑ k ∈ A, (1 / (k.totient : ℝ)) * (sieveV d ^ 4 / G ^ 2) := by
      apply sum_le_sum
      intro k hk
      have hk' := (mem_filter.mp (mem_filter.mp hk).1).2.ne_zero
      have ht := totient_cast_pos hk'
      have hu : |sieveSlice Z W d b k| ≤ sieveV d ^ 2 / (k.totient * G) :=
        sieveSlice_bound W hZ hd hb hk'
      unfold u
      calc
        _ ≤ (k.totient:ℝ) * (sieveV d ^ 2 / (k.totient * G)) ^ 2 := by
          rw [← sq_abs (sieveSlice Z W d b k)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu 2) ht.le
        _ = _ := by field_simp
    _ = _ := by
      rw [← sum_mul]
      change G * (sieveV d ^ 4 / G ^ 2) = sieveV d ^ 4 / G
      field_simp

/-- The conditional second-moment estimate once the finite period
calculation for each divisor b is supplied. The finite sample space Ω
can be any complete system of residues in the prescribed class. -/
theorem sieve_conditional_bound {ι : Type*} {Z d : ℕ} (W : ℕ) (hZ : 0 < Z)
    (hd : d ≠ 0) (a : ℕ) (Ω : Finset ι) (hΩ : Ω.Nonempty)
    (u : ℕ → ι → ℝ) (K : ℕ → Finset ℕ)
    (hperiod : ∀ b ∈ (a.gcd d).divisors, (∑ x ∈ Ω, u b x ^ 2) =
      (Ω.card:ℝ) * ∑ k ∈ K b, (k.totient:ℝ) * sieveSlice Z W d b k ^ 2) :
    (∑ x ∈ Ω, (∑ b ∈ (a.gcd d).divisors, u b x) ^ 2) / Ω.card ≤
      sieveV d ^ 4 * ((a.gcd d).divisors.card:ℝ) ^ 2 / coprimeSieveMass Z W := by
  let B := (a.gcd d).divisors
  have hΩ' : (0:ℝ) < Ω.card := by exact_mod_cast card_pos.mpr hΩ
  rw [div_le_iff₀ hΩ']
  calc
    _ ≤ ∑ x ∈ Ω, (B.card:ℝ) * ∑ b ∈ B, u b x ^ 2 :=
      sum_le_sum fun x _ => sq_sum_le_card_mul_sum_sq
    _ = (B.card:ℝ) * ∑ b ∈ B, ∑ x ∈ Ω, u b x ^ 2 := by
      rw [← mul_sum,sum_comm]
    _ ≤ (B.card:ℝ) * ∑ _b ∈ B, (Ω.card:ℝ) * (sieveV d ^ 4 / coprimeSieveMass Z W) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro b hb
      rw [hperiod b hb]
      exact mul_le_mul_of_nonneg_left (sieveSlice_square_bound W hZ hd
        ((Nat.dvd_of_mem_divisors hb).trans (Nat.gcd_dvd_right a d)) (K b)) hΩ'.le
    _ = _ := by
      rw [sum_const,nsmul_eq_mul]
      unfold B
      ring

end
end GrossCrossings.Directional
