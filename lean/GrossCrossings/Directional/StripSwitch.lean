import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moving weight from primes to prescribed semiprimes

The primes in each cell and the sizes of the weights are external
inputs. The finite identities do not require the cells, sources or
targets to be distinct. Type I is restricted to nontrivial divisors
below the band. The Type II variable is the smaller side.
-/

open Finset Filter

namespace GrossCrossings.Directional.StripSwitch
noncomputable section

theorem divisors {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hm : 1 < m) (hd : m ∣ p * q) : m = p ∨ m = q ∨ m = p * q := by
  by_cases h : p ∣ m
  · obtain ⟨k, rfl⟩ := h
    have hk := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
    rcases (Nat.dvd_prime hq).mp hk with he | he
    · exact Or.inl (by rw [he, mul_one])
    · exact Or.inr (Or.inr (by rw [he]))
  · have hk := (hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd
    exact Or.inr (Or.inl (((Nat.dvd_prime hq).mp hk).resolve_left hm.ne'))

theorem smaller_factor {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hm : 1 < m) (hl : m < q) (hd : m ∣ p * q) : m = p := by
  rcases divisors hp hq hm hd with he | he | he
  · exact he
  · exact (hl.ne he).elim
  · exact (hl.not_ge (he.symm ▸ Nat.le_mul_of_pos_left q hp.pos)).elim

/-- All exchanges share the two endpoints of the small factor band. -/
structure Exchange (lo hi : ℝ) where
  source : ℕ
  p : ℕ
  q : ℕ
  source_prime : source.Prime
  p_prime : p.Prime
  q_prime : q.Prime
  band : lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi
  mass : ℝ

variable {lo hi : ℝ} {ι : Type*}

def Exchange.change (e : Exchange lo hi) (n : ℕ) : ℝ :=
  (if n = e.p * e.q then e.mass else 0) - (if n = e.source then e.mass else 0)

def switched (b : ℕ → ℝ) (I : Finset ι) (e : ι → Exchange lo hi) (n : ℕ) : ℝ :=
  b n + ∑ i ∈ I, (e i).change n

theorem unchanged {m : ℕ} (I : Finset ι) (e : ι → Exchange lo hi)
    (hm : 1 < m)
    (hsm : ∀ i ∈ I, m < (e i).source ∧ m < (e i).q)
    (hout : ¬ (lo ≤ (m : ℝ) ∧ (m : ℝ) ≤ hi))
    (b : ℕ → ℝ) (n : ℕ) : switched b I e (m * n) = b (m * n) := by
  unfold switched
  apply add_eq_left.mpr
  apply sum_eq_zero
  intro i hi'
  obtain ⟨hs, hq⟩ := hsm i hi'
  have h₁ : m * n ≠ (e i).source := by
    intro he
    have hd : m ∣ (e i).source := ⟨n, he.symm⟩
    exact hs.ne (((Nat.dvd_prime (e i).source_prime).mp hd).resolve_left hm.ne')
  have h₂ : m * n ≠ (e i).p * (e i).q := by
    intro he
    have h := smaller_factor (e i).p_prime (e i).q_prime hm hq ⟨n, he.symm⟩
    exact hout (h.symm ▸ (e i).band)
  simp [Exchange.change, h₁, h₂]

theorem typeI {m : ℕ} (I : Finset ι) (e : ι → Exchange lo hi)
    (hm : 1 < m) (hl : (m : ℝ) < lo)
    (hsm : ∀ i ∈ I, lo ≤ ((e i).source : ℝ) ∧ lo ≤ ((e i).q : ℝ))
    (b : ℕ → ℝ) (N : Finset ℕ) :
    ∑ n ∈ N, switched b I e (m * n) = ∑ n ∈ N, b (m * n) := by
  refine sum_congr rfl (fun n _ => unchanged I e hm ?_ (fun h => hl.not_ge h.1) b n)
  intro i hi'
  exact ⟨by exact_mod_cast hl.trans_le (hsm i hi').1,
    by exact_mod_cast hl.trans_le (hsm i hi').2⟩

theorem typeII (I : Finset ι) (e : ι → Exchange lo hi) (b : ℕ → ℝ)
    (M N : Finset ℕ) (hM : ∀ m ∈ M, 1 < m ∧ ¬ (lo ≤ (m : ℝ) ∧ (m : ℝ) ≤ hi))
    (hsm : ∀ m ∈ M, ∀ i ∈ I, m < (e i).source ∧ m < (e i).q) (c : ℕ → ℕ → ℝ) :
    (∑ m ∈ M, ∑ n ∈ N, c m n * switched b I e (m * n)) =
      ∑ m ∈ M, ∑ n ∈ N, c m n * b (m * n) := by
  refine sum_congr rfl (fun m hm => sum_congr rfl (fun n _ => ?_))
  rw [unchanged I e (hM m hm).1 (hsm m hm) (hM m hm).2]

private theorem single_test (e : Exchange lo hi) (N : Finset ℕ)
    (hs : e.source ∈ N) (ht : e.p * e.q ∈ N) (φ : ℕ → ℝ) :
    (∑ n ∈ N, φ n * e.change n) = (φ (e.p * e.q) - φ e.source) * e.mass := by
  simp only [Exchange.change, mul_sub, mul_ite, mul_zero, sum_sub_distrib]
  rw [sum_ite_eq' N (e.p * e.q), sum_ite_eq' N e.source, if_pos ht, if_pos hs, sub_mul]

theorem test_change (I : Finset ι) (e : ι → Exchange lo hi) (N : Finset ℕ)
    (hN : ∀ i ∈ I, (e i).source ∈ N ∧ (e i).p * (e i).q ∈ N)
    (b φ : ℕ → ℝ) :
    (∑ n ∈ N, φ n * switched b I e n) =
      (∑ n ∈ N, φ n * b n) +
      ∑ i ∈ I, (φ ((e i).p * (e i).q) - φ (e i).source) * (e i).mass := by
  simp only [switched, mul_add, sum_add_distrib, mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl (fun i hi' => single_test _ _ (hN i hi').1 (hN i hi').2 _)

theorem cell_mass {α : Type*} [DecidableEq α] (I : Finset ι) (e : ι → Exchange lo hi)
    (N : Finset ℕ) (hN : ∀ i ∈ I, (e i).source ∈ N ∧ (e i).p * (e i).q ∈ N)
    (cell : ℕ → α) (hc : ∀ i ∈ I, cell ((e i).p * (e i).q) = cell (e i).source)
    (b : ℕ → ℝ) (c : α) :
    (∑ n ∈ N with cell n = c, switched b I e n) = ∑ n ∈ N with cell n = c, b n := by
  have h := test_change I e N hN b (fun n => if cell n = c then 1 else 0)
  rw [sum_eq_zero (s := I) (fun i hi' => by rw [hc i hi', sub_self, zero_mul]), add_zero] at h
  simpa [sum_filter] using h

theorem prime_mass (I : Finset ι) (e : ι → Exchange lo hi) (N : Finset ℕ)
    (hN : ∀ i ∈ I, (e i).source ∈ N ∧ (e i).p * (e i).q ∈ N)
    (b : ℕ → ℝ) :
    (∑ n ∈ N with n.Prime, switched b I e n) =
      (∑ n ∈ N with n.Prime, b n) - ∑ i ∈ I, (e i).mass := by
  have h := test_change I e N hN b (fun n => if n.Prime then 1 else 0)
  have hne (i : ι) : ¬ ((e i).p * (e i).q).Prime := by
    intro hmul
    have he := ((Nat.dvd_prime hmul).mp (dvd_mul_right (e i).p (e i).q)).resolve_left
      (e i).p_prime.ne_one
    exact (lt_mul_of_one_lt_right (e i).p_prime.pos (e i).q_prime.one_lt).ne he
  simpa [sum_filter, hne, Exchange.source_prime, sum_neg_distrib, sub_eq_add_neg] using h

/-- Exactly the open exponent condition for an admissible cell width. -/
theorem cell_width (γ : ℝ) :
    (∃ η : ℝ, 0 < η ∧ (749875 / 1000000 - η - γ) > (1 - γ) * (7 / 12)) ↔
      γ < 3997 / 10000 := by
  constructor
  · rintro ⟨η, hη, hg⟩
    linarith
  · intro h
    exact ⟨(3997 / 10000 - γ) * (5 / 24), by linarith, by linarith⟩

/-- The redistribution rule is immaterial for support statements. -/
def ChangedOnly (lo hi : ℝ) (a b : ℕ → ℝ) : Prop :=
  ∀ n, a n ≠ b n → n.Prime ∨ ∃ p q : ℕ,
    p.Prime ∧ q.Prime ∧ p < q ∧ lo < (p : ℝ) ∧ (p : ℝ) ≤ hi ∧ n = p * q

private theorem composite {u v : ℕ} (hu : 1 < u) (hv : 1 < v) : ¬ (u * v).Prime := by
  intro h
  have he := ((Nat.dvd_prime h).mp (dvd_mul_right u v)).resolve_left hu.ne'
  exact (lt_mul_of_one_lt_right (show 0 < u by omega) hv).ne he

theorem orientations {a b : ℕ → ℝ} (hab : ChangedOnly lo hi a b) {u v : ℕ}
    (hu : 1 < u) (hv : 1 < v) (hc : a (u * v) ≠ b (u * v)) :
    u.Prime ∧ v.Prime ∧
      ((u < v ∧ lo < (u : ℝ) ∧ (u : ℝ) ≤ hi) ∨
       (v < u ∧ lo < (v : ℝ) ∧ (v : ℝ) ≤ hi)) := by
  obtain ⟨p, q, hp, hq, hpq, hl, hh, he⟩ :=
    (hab (u * v) hc).resolve_left (composite hu hv)
  rcases divisors hp hq hu (show u ∣ p * q from ⟨v, he.symm⟩) with hup | huq | heq
  · subst u
    have hvq := Nat.eq_of_mul_eq_mul_left hp.pos he
    subst v
    exact ⟨hp, hq, Or.inl ⟨hpq, hl, hh⟩⟩
  · subst u
    rw [mul_comm p q] at he
    have hvp := Nat.eq_of_mul_eq_mul_left hq.pos he
    subst v
    exact ⟨hq, hp, Or.inr ⟨hpq, hl, hh⟩⟩
  · exact ((lt_mul_of_one_lt_right (show 0 < u by omega) hv).ne (heq.trans he.symm)).elim

theorem triples {a b : ℕ → ℝ} (hab : ChangedOnly lo hi a b) {u v w : ℕ}
    (hu : 1 < u) (hv : 1 < v) (hw : 1 < w) : a (u * v * w) = b (u * v * w) := by
  by_contra hc
  have huv := hu.trans (lt_mul_of_one_lt_right (show 0 < u by omega) hv)
  exact composite hu hv (orientations hab huv hw hc).1

/-- Beyond a fixed threshold, even (2P)^α lies below P^β.
Consequently no m in the nontrivial Type I range can see a change. -/
theorem eventual_typeI {α β : ℝ} (hα : α < β) (hβ : β < 1) :
    ∀ᶠ P : ℝ in atTop, ∀ (a b : ℕ → ℝ) (hi : ℝ),
      ChangedOnly (P ^ β) hi a b → (∀ n, a n ≠ b n → P < (n : ℝ)) →
      ∀ m : ℕ, 1 < m → (m : ℝ) ≤ (2 * P) ^ α →
        ∀ n : ℕ, m ∣ n → a n = b n := by
  have hlim := tendsto_rpow_atTop (sub_pos.mpr hα)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    hlim.eventually (eventually_gt_atTop ((2 : ℝ) ^ α))] with P hp hpow
  intro a b hi' hab hsupport m hm hmn n hd
  have hp₀ : 0 < P := by linarith
  have hmb : (m : ℝ) < P ^ β := by
    apply lt_of_le_of_lt hmn
    rw [Real.mul_rpow (by norm_num) hp₀.le]
    calc
      _ < P ^ (β - α) * P ^ α := mul_lt_mul_of_pos_right hpow (by positivity)
      _ = _ := by rw [← Real.rpow_add hp₀, sub_add_cancel]
  have hmP : (m : ℝ) < P := by
    exact hmb.trans_le ((Real.rpow_le_rpow_of_exponent_le hp.le hβ.le).trans_eq
      (Real.rpow_one _))
  by_contra hc
  have hmn' : m < n := by exact_mod_cast hmP.trans (hsupport n hc)
  obtain ⟨v, rfl⟩ := hd
  have hv : 1 < v := by
    by_contra! hv'
    exact hmn'.not_ge ((Nat.mul_le_mul_left m hv').trans_eq (mul_one _))
  rcases (orientations hab hm hv hc).2.2 with h | h
  · exact hmb.not_ge h.2.1.le
  · exact hmb.not_ge (h.2.1.trans (by exact_mod_cast h.1)).le

/-- In the tested range u ≤ √(2P), the other factor cannot be the
smaller prime in the band for sufficiently large P. -/
theorem eventual_typeII {γ : ℝ} (hg : γ < 1 / 2) :
    ∀ᶠ P : ℝ in atTop, ∀ (a b : ℕ → ℝ) (lo : ℝ),
      ChangedOnly lo (P ^ γ) a b → (∀ n, a n ≠ b n → P < (n : ℝ)) →
      ∀ u v : ℕ, 1 < u → 1 < v → (u : ℝ) ^ 2 ≤ 2 * P →
        a (u * v) ≠ b (u * v) → u.Prime ∧ v.Prime ∧ lo < (u : ℝ) ∧ (u : ℝ) ≤ P ^ γ := by
  have hlim := tendsto_rpow_atTop (show 0 < 1 - (γ + γ) by linarith)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    hlim.eventually (eventually_gt_atTop (2 : ℝ))] with P hp hpow
  intro a b lo' hab hs u v hu hv hu' hc
  obtain ⟨h₁, h₂, ho⟩ := orientations hab hu hv hc
  refine ⟨h₁, h₂, ?_⟩
  rcases ho with h | h
  · exact h.2
  have hp₀ : 0 < P := by linarith
  have hvsq : (v : ℝ) ^ 2 ≤ P ^ (γ + γ) := by
    rw [Real.rpow_add hp₀, sq]
    exact mul_self_le_mul_self (by positivity) h.2.2
  have hprod : 2 * P ^ (γ + γ) < P := by
    calc
      _ < P ^ (1 - (γ + γ)) * P ^ (γ + γ) := mul_lt_mul_of_pos_right hpow (by positivity)
      _ = _ := by rw [← Real.rpow_add hp₀, sub_add_cancel, Real.rpow_one]
  have hlt : P < (u : ℝ) * v := by simpa using hs (u * v) hc
  have hsq := pow_lt_pow_left₀ hlt hp₀.le (by decide : (2 : ℕ) ≠ 0)
  rw [mul_pow] at hsq
  have hbound := mul_le_mul hu' hvsq (by positivity) (by positivity)
  exact (hsq.not_ge (hbound.trans (by nlinarith [mul_lt_mul_of_pos_left hprod hp₀]))).elim

end
end GrossCrossings.Directional.StripSwitch
