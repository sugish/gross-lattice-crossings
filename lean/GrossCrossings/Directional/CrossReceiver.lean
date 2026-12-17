import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace GrossCrossings.Directional.CrossReceiver

/-!
# The local four-prime switch

The integer cutoff M and the logarithmic bands are finite hypotheses.
The supply of products and the redistribution of weight within a
short interval are separate analytic arguments.
-/

section Divisors

variable {m M a b c d : ℕ}

private theorem prime_if_small {n : ℕ} (hm : 1 < m) (hmM : m ≤ M) (hM : M < a^2)
    (h : m ∣ n) (hp : ∀ p : ℕ, p.Prime → p ∣ n → a ≤ p) : m.Prime := by
  by_contra hnot
  have hle := hp m.minFac (Nat.minFac_prime hm.ne') ((Nat.minFac_dvd m).trans h)
  have hs : a^2 ≤ m.minFac^2 := Nat.pow_le_pow_left hle _
  exact not_lt_of_ge (hs.trans (Nat.minFac_sq_le_self (by omega) hnot)) (hmM.trans_lt hM)

/-- For a recipient only the three small primes are visible. -/
theorem recipient_divisors (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (hab : a < b) (hbc : b < c) (hcM : c ≤ M) (hMd : M < d) (hM : M < a^2)
    (hm : 1 < m) (hmM : m ≤ M) :
    m ∣ a*b*c*d ↔ m = a ∨ m = b ∨ m = c := by
  have hf (p : ℕ) (hp : p.Prime) :
      p ∣ a*b*c*d ↔ ((p = a ∨ p = b) ∨ p = c) ∨ p = d := by
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp ha, Nat.prime_dvd_prime_iff_eq hp hb,
      Nat.prime_dvd_prime_iff_eq hp hc, Nat.prime_dvd_prime_iff_eq hp hd]
  have hlow (p : ℕ) (hp : p.Prime) (h : p ∣ a*b*c*d) : a ≤ p := by
    have := (hf p hp).mp h
    omega
  constructor
  · intro h
    have := (hf m (prime_if_small hm hmM hM h hlow)).mp h
    omega
  · rintro (rfl|rfl|rfl)
    · exact (hf _ ha).mpr (by simp)
    · exact (hf _ hb).mpr (by simp)
    · exact (hf _ hc).mpr (by simp)

/-- For a donor the visible nontrivial divisor is its smaller prime. -/
theorem donor_divisors (ha : a.Prime) (hd : d.Prime) (haM : a ≤ M) (hMd : M < d)
    (hM : M < a^2) (hm : 1 < m) (hmM : m ≤ M) : m ∣ a*d ↔ m = a := by
  have hf (p : ℕ) (hp : p.Prime) : p ∣ a*d ↔ p = a ∨ p = d := by
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp ha, Nat.prime_dvd_prime_iff_eq hp hd]
  constructor
  · intro h
    have hlow (p : ℕ) (hp : p.Prime) (h : p ∣ a*d) : a ≤ p := by
      have := (hf p hp).mp h
      omega
    have := (hf m (prime_if_small hm hmM hM h hlow)).mp h
    omega
  · rintro rfl
    exact dvd_mul_right _ _

theorem large_pair_invisible (ha : a.Prime) (hb : b.Prime) (hMa : M < a) (hMb : M < b)
    (hm : 1 < m) (hmM : m ≤ M) : ¬m ∣ a*b := by
  intro h
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hm.ne'
  have hdiv := hpm.trans h
  rw [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp ha, Nat.prime_dvd_prime_iff_eq hp hb] at hdiv
  have := Nat.le_of_dvd (by omega : 0 < m) hpm
  omega

/-- One recipient balances all three donors on each nontrivial Type I
modulus. Both additional large semiprimes are invisible there. -/
theorem balance_divisors {A B C e f : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (hA : A.Prime) (hB : B.Prime) (hC : C.Prime) (he : e.Prime) (hf : f.Prime)
    (hab : a < b) (hbc : b < c) (hcM : c ≤ M) (hMd : M < d) (hM : M < a^2)
    (hMA : M < A) (hMB : M < B) (hMC : M < C) (hMe : M < e) (hMf : M < f)
    (hm : 1 < m) (hmM : m ≤ M) :
    (if m ∣ a*b*c*d then 1 else 0 : ℤ) -
      (if m ∣ a*A then 1 else 0) - (if m ∣ b*B then 1 else 0) -
      (if m ∣ c*C then 1 else 0) + 2 * (if m ∣ e*f then 1 else 0) = 0 := by
  have hMb := hM.trans_le (Nat.pow_le_pow_left hab.le 2)
  have hMc := hMb.trans_le (Nat.pow_le_pow_left hbc.le 2)
  simp only [recipient_divisors ha hb hc hd hab hbc hcM hMd hM hm hmM,
    donor_divisors ha hA (by omega) hMA hM hm hmM, donor_divisors hb hB (by omega) hMB hMb hm hmM,
    donor_divisors hc hC hcM hMC hMc hm hmM, if_neg (large_pair_invisible he hf hMe hMf hm hmM)]
  split_ifs <;> omega

end Divisors

section Bands

variable {a b c d u p q h : ℝ}

/-- Logarithms are measured to base P. -/
structure Band (a b c d : ℝ) : Prop where
  aMin : 0.19 ≤ a
  ab : a < b
  bMax : b ≤ 0.192
  cMin : 0.205 ≤ c
  cMax : c ≤ 0.210
  dMin : 0.405 < d
  dMax : d < 0.416
  nMin : 1 ≤ a+b+c+d
  nMax : a+b+c+d ≤ 1.000001

/-- The first three candidates are the pairs ab, ac, bc, respectively.
Each triple records the left logarithm and the two least-prime logarithms. -/
def pairs (a b c u p q : ℝ) : Prop :=
  (u = a+b ∧ p = a ∧ q = c) ∨ (u = a+c ∧ p = a ∧ q = b) ∨
  (u = b+c ∧ p = b ∧ q = a)

/-- The ten choices with composite left side, in increasing prime order. -/
def composite (a b c d u p q : ℝ) : Prop :=
  pairs a b c u p q ∨
  (u = a+d ∧ p = a ∧ q = b) ∨ (u = b+d ∧ p = b ∧ q = a) ∨
  (u = c+d ∧ p = c ∧ q = a) ∨ (u = a+b+c ∧ p = a ∧ q = d) ∨
  (u = a+b+d ∧ p = a ∧ q = c) ∨ (u = a+c+d ∧ p = a ∧ q = b) ∨
  (u = b+c+d ∧ p = b ∧ q = a)

/-- The fourteen ordered splittings into nonempty sides. -/
def oriented (a b c d u p q : ℝ) : Prop :=
  composite a b c d u p q ∨
  (u = a ∧ p = a ∧ q = b) ∨ (u = b ∧ p = b ∧ q = a) ∨
  (u = c ∧ p = c ∧ q = a) ∨ (u = d ∧ p = d ∧ q = a)

def exactCut (t u p q : ℝ) : Prop :=
  0.3759*t < u ∧ u ≤ (1-0.3759)*t ∧ u-p ≤ 0.3759*t ∧ p ≤ q

/-- The bound on the product left after removing the least prime excludes
the three pairs containing d and all triples before testing order. -/
theorem possible_pairs (hb : Band a b c d) (ho : composite a b c d u p q)
    (hs : u - p ≤ 0.376) : pairs a b c u p q := by
  obtain ⟨ha,hab,_,hc,_,hd,_,_,_⟩ := hb
  rcases ho with e|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|
    ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · exact e
  all_goals exfalso; linarith only [ha,hab,hc,hd,hs]

/-- Only ab and ac pass the exact signed test. Both have even length. -/
theorem exact_two (hb : Band a b c d) (ho : oriented a b c d u p q) :
    exactCut (a+b+c+d) u p q ↔
      (u = a+b ∧ p = a ∧ q = c) ∨ (u = a+c ∧ p = a ∧ q = b) := by
  have h := hb
  obtain ⟨ha,hab,hb',hc,hc',hd,_,hn,hn'⟩ := h
  constructor
  · rintro ⟨hmin,_,hs,hpq⟩
    rcases ho with hh|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · rcases possible_pairs hb hh (by linarith only [hs,hn']) with e|e|⟨_,hp,hq⟩
      · exact .inl e
      · exact .inr e
      · exfalso; linarith only [hab,hpq,hp,hq]
    all_goals exfalso; linarith only [hmin,hpq,ha,hab,hb',hc',hd,hn]
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    all_goals
      unfold exactCut
      refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ha,hab,hb',hc,hc',hn,hn']

/-- All three candidate pairs satisfy the size tests everywhere on the
closed box, even before testing the relative order of the least primes. -/
theorem closed_box (hb : Band a b c d) (hpq : pairs a b c u p q)
    (hh : h < 0.000001) {U V T : ℝ}
    (hU : u-h ≤ U) (hU' : U ≤ u+h) (hV : (a+b+c+d-u)-h ≤ V) (hT : p-h ≤ T) :
    0.3759+h ≤ U ∧ 0.3759+h ≤ V ∧ U-T ≤ 0.3759 ∧ 0.18795 ≤ T := by
  obtain ⟨ha,hab,hb',hc,hc',_,_,hn,_⟩ := hb
  rcases hpq with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  all_goals
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ha,hab,hb',hc,hc',hn,hh,hU,hU',hV,hT]

/-- The short prime of a donor rules it out of both the exact and
the two-prime box tests, in either orientation. -/
theorem donor_cut {x y U : ℝ} (hx : x ≤ 0.210) (hy : 0.78 < y)
    (hn : 1 ≤ x+y) (hU : U ≤ x+h) :
    ¬exactCut (x+y) x x y ∧ ¬exactCut (x+y) y y x ∧ U < 0.3759+h := by
  refine ⟨fun he => ?_,fun he => ?_,?_⟩
  · linarith only [he.1,hx,hn]
  · linarith only [he.2.2.2,hx,hy]
  · linarith only [hx,hU]

/-- Each large semiprime has one exact orientation and two half-weight
box orientations. -/
theorem large_cut {x y U V : ℝ} (hx : 0.38 < x) (hxy : x < y)
    (hn' : x+y ≤ 1.000001) (hh : h < 0.000001)
    (hU : x-h ≤ U) (hV : y-h ≤ V) :
    exactCut (x+y) x x y ∧ ¬exactCut (x+y) y y x ∧ 0.3759+h ≤ U ∧ 0.3759+h ≤ V := by
  refine ⟨⟨?_,?_,?_,hxy.le⟩, fun he => (not_le_of_gt hxy) he.2.2.2, ?_, ?_⟩
  all_goals linarith

end Bands

noncomputable section

/-- A closed box passes the old order test exactly for strict cell order. -/
def original (i j : ℕ) : ℝ := if i < j then 1 else 0

/-- In a tied candidate the lowest cell contains one prime on each side. -/
def corrected (i j : ℕ) : ℝ := original i j + (if i = j then 1/2 else 0)

/-- Order comparisons for the three candidate pairs ab, ac and bc. -/
def score (f : ℕ → ℕ → ℝ) (A B C : ℕ) := f A C + f A B + f B A

theorem cell_scores {A B C : ℕ} (hAB : A ≤ B) (hBC : B < C) :
    score original A B C = (if A = B then 1 else 2) ∧ score corrected A B C = 2 := by
  have hAC := lt_of_le_of_lt hAB hBC
  rcases hAB.eq_or_lt with rfl | h
  · norm_num [score, original, corrected, hAC, hAC.ne]
  · norm_num [score, original, corrected, hAC, hAC.ne, h, h.ne, h.ne', not_lt_of_ge h.le]

/-- Per unit at the recipient, remove one at each of three donors and
add two at large semiprimes. The signed loss is confined to the old test
at a tie. The equation at modulus one records preservation of total weight. -/
theorem switch_effects {A B C : ℕ} (hAB : A ≤ B) (hBC : B < C) :
    (1 - 3 * 1 + 2 * 1 : ℝ) = 0 ∧
    (2 - 3 * 0 + 2 * (-1) : ℝ) = 0 ∧
    score original A B C - 3 * 0 + 2 * (-1/2 - 1/2) = (if A = B then -1 else 0) ∧
    score corrected A B C - 3 * 0 + 2 * (-1/2 - 1/2) = 0 := by
  obtain ⟨ho,hc⟩ := cell_scores hAB hBC
  rw [ho,hc]
  split <;> norm_num

end

end GrossCrossings.Directional.CrossReceiver
