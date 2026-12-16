import GrossCrossings.Directional.DelayCorrection
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Prime.Int

/-!
# The two progressions of fourth coefficients

The list below is a list of candidates. It does not assert prime
values for the polynomials, nor that every candidate actually occurs
as a cluster value. The signs give alternating entries in one strictly
increasing list. A coefficient recovers its two integer parameters.
-/

namespace GrossCrossings.Directional.DelayCorrection
noncomputable section

/-- The two signs share the same divisibility constraint, but the
first multiple of four is excluded only on the positive branch. -/
def Allowed (t D : ℤ) : Prop := |t| = 1 ∧ 0 < D ∧ 4 ∣ D ∧ ¬ (t = 1 ∧ D = 4)

variable {t D t' D' r d : ℤ}

private theorem signs {a : ℤ} (h : |a| = 1) : a = 1 ∨ a = -1 := by
  rcases le_total 0 a with ha|ha
  · exact Or.inl ((abs_of_nonneg ha).symm.trans h)
  rw [abs_of_nonpos ha] at h
  omega

theorem allowed_iff :
    Allowed t D ↔ (∃ j : ℕ, t = 1 ∧ D = 8 + 4*(j:ℤ)) ∨
                    (∃ j : ℕ, t = -1 ∧ D = 4 + 4*(j:ℤ)) := by
  constructor
  · rintro ⟨ht,hd,h₄,hex⟩
    rcases signs ht with h|h
    · exact Or.inl ⟨(D/4-2).toNat,h,by omega⟩
    exact Or.inr ⟨(D/4-1).toNat,h,by omega⟩
  rintro (⟨j,rfl,rfl⟩|⟨j,rfl,rfl⟩) <;>
    exact ⟨by norm_num, by omega, by omega, by omega⟩

private def digit (i : ℕ) : ℤ :=
  37 + 208*((i/2:ℕ):ℤ) + 52*((i%2:ℕ):ℤ)

/-- Enumeration starts at zero, with t = 1 at even indices. -/
def candidate (i : ℕ) : ℝ := (digit i : ℝ)/156

theorem positive_branch (j : ℕ) :
    quartic 1 (8+4*(j:ℤ)) = candidate (2*j) ∧
    candidate (2*j) = 37/156 + 4*(j:ℝ)/3 := by
  have hd : digit (2*j) = 37+208*(j:ℤ) := by unfold digit; omega
  rw [candidate,hd,quartic]
  push_cast
  constructor <;> ring

theorem negative_branch (j : ℕ) :
    quartic (-1) (4+4*(j:ℤ)) = candidate (2*j+1) ∧
    candidate (2*j+1) = 89/156 + 4*(j:ℝ)/3 := by
  have hd : digit (2*j+1) = 89+208*(j:ℤ) := by unfold digit; omega
  rw [candidate,hd,quartic]
  push_cast
  constructor <;> ring

theorem consecutive_gaps (j : ℕ) :
    candidate (2*j+1) - candidate (2*j) = 1/3 ∧
    candidate (2*(j+1)) - candidate (2*j+1) = 1 := by
  rw [(positive_branch j).2,(negative_branch j).2,(positive_branch (j+1)).2]
  push_cast
  constructor <;> ring

theorem candidate_separation {i j : ℕ} (h : i < j) :
    candidate i + 1/3 ≤ candidate j := by
  have hd : digit i + 52 ≤ digit j := by unfold digit; omega
  have hh : (digit i : ℝ) + 52 ≤ (digit j : ℝ) := by exact_mod_cast hd
  unfold candidate
  linarith only [hh]

theorem candidate_strict : StrictMono candidate := by
  intro i j h
  linarith only [candidate_separation h]

/-- Equal candidate coefficients identify both the sign and the
difference between the two minima. -/
theorem quartic_unique (h : Allowed t D) (h' : Allowed t' D') :
    quartic t D = quartic t' D' ↔ t = t' ∧ D = D' := by
  constructor
  · intro he
    have ee : -249-130*t+52*D = -249-130*t'+52*D' := by
      apply Int.cast_injective (α := ℝ)
      rw [← quartic_scale,← quartic_scale,he]
    have ht := signs h.1
    have ht' := signs h'.1
    have hd := h.2.2.1
    have hd' := h'.2.2.1
    constructor <;> omega
  rintro ⟨rfl,rfl⟩
  rfl

/-- A necessary and sufficient test for list membership. The
quantifiers concern integer parameters, not the existence of primes. -/
theorem candidate_iff (x : ℝ) :
    (∃ t D : ℤ, Allowed t D ∧ quartic t D = x) ↔ ∃! i : ℕ, candidate i = x := by
  constructor
  · rintro ⟨t,D,h,rfl⟩
    have hex : ∃ i, candidate i = quartic t D := by
      rcases allowed_iff.mp h with ⟨j,rfl,rfl⟩|⟨j,rfl,rfl⟩
      · exact ⟨_,(positive_branch j).1.symm⟩
      exact ⟨_,(negative_branch j).1.symm⟩
    obtain ⟨i,hi⟩ := hex
    exact ⟨i,hi,fun j hj => candidate_strict.injective (hj.trans hi.symm)⟩
  rintro ⟨i,rfl,_⟩
  obtain ⟨j,hj⟩ : ∃ j, i = 2*j ∨ i = 2*j+1 := ⟨i/2, by omega⟩
  rcases hj with rfl|rfl
  · exact ⟨_,_,allowed_iff.mpr (Or.inl ⟨j,rfl,rfl⟩),(positive_branch j).1⟩
  exact ⟨_,_,allowed_iff.mpr (Or.inr ⟨j,rfl,rfl⟩),(negative_branch j).1⟩

theorem finite_below (B : ℝ) :
    {x : ℝ | x ≤ B ∧ ∃ t D : ℤ, Allowed t D ∧ quartic t D = x}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt (3*B)
  apply ((Set.finite_lt_nat N).image candidate).subset
  rintro x ⟨hx,ha⟩
  obtain ⟨i,hi,_⟩ := (candidate_iff x).mp ha
  refine ⟨i,?_,hi⟩
  have hc : 52*(i:ℤ) ≤ digit i := by unfold digit; omega
  have hr : 52*(i:ℝ) ≤ (digit i : ℝ) := by exact_mod_cast hc
  have hle : (i:ℝ) < (N:ℝ) := by
    unfold candidate at hi
    linarith only [hN,hx,hi,hr]
  show i < N
  exact_mod_cast hle

/-! ## Clearing denominators in the two rounding identities -/

/-- Twelve times the proposed norm in the fourth-term construction. -/
def roundedNumerator (t D r d : ℤ) : ℤ :=
  12*r^2*d -10*r^3 + (22*t-16*D+13)*r^2 - (2+6*t)*r + 4*D -10*t -7

theorem rounded_square {W b m : ℤ} (ht : |t| = 1) (hm : m = r+t) (hW : W = r^2-1)
    (hd : 4*r^2*b = d+W^2) :
    (d-t*m*W)^2 - 4*r^2*b*m^2 = d*(4*r^2*b-r^2*m^2) := by
  rw [hd,hW,hm]
  rcases signs ht with rfl|rfl <;> ring

theorem rounded_all {b : ℤ} (ht : |t| = 1) (hd : 3*d = 13*r^4+2*r^2-3)
    (hb : 3*b = 4*r^2-1) :
    12*r*(r^2*d+(r+t-D+1)*b) - 6*(d-t*(r+t)*(r^2-1)) - 3*r*(r+t)^2 =
      r * roundedNumerator t D r d := by
  have he := congrArg (fun x : ℤ => r*(r+t-D+1)*x) hb
  unfold roundedNumerator
  rcases signs ht with rfl|rfl <;> linarith only [hd,he]

/-! ## Fixed divisors at primes at least five -/

/-- Forty-eight times the polynomial prime candidate. -/
def primeForm (t D r : ℤ) : ℤ :=
  let g := 13*r^4+2*r^2-3
  g^2 + 4*(r+t-D)*g - 12*(r+t)^2

/-- Link with the prime parameter after clearing denominators. -/
theorem primeForm_eq (hd : 3*d = 13*r^4+2*r^2-3) :
    primeForm t D r = 3 * (3*d^2 + 4*(r+t-D)*d - 4*(r+t)^2) := by
  unfold primeForm
  rw [← hd]
  ring

theorem sign_diff (t D : ℤ) :
    primeForm t D 1 - primeForm t D (-1) = 48*(2-t) := by
  unfold primeForm
  ring

private theorem not_dvd_48 {ℓ : ℤ} (hl : 5 ≤ ℓ) (hp : Prime ℓ) : ¬ ℓ ∣ 48 := by
  intro h
  rw [show (48:ℤ) = 2^4*3 by decide] at h
  rcases hp.dvd_or_dvd h with h|h
  · have := Int.le_of_dvd (by decide : (0:ℤ)<2) (hp.dvd_of_dvd_pow h)
    omega
  have := Int.le_of_dvd (by decide : (0:ℤ)<3) h
  omega

theorem sign_witness {ℓ : ℤ} (hl : 5 ≤ ℓ) (hp : Prime ℓ) (ht : |t| = 1) (D : ℤ) :
    ¬ ℓ ∣ primeForm t D 1 ∨ ¬ ℓ ∣ primeForm t D (-1) := by
  by_contra! h
  have hd := dvd_sub h.1 h.2
  rw [sign_diff] at hd
  have hh := (hp.dvd_or_dvd hd).resolve_left (not_dvd_48 hl hp)
  have := signs ht
  have := Int.le_of_dvd (by omega : 0 < 2-t) hh
  omega

private theorem primeForm_congr {ℓ r s : ℤ} (t D : ℤ) (h : r ≡ s [ZMOD ℓ]) :
    primeForm t D r ≡ primeForm t D s [ZMOD ℓ] := by
  have hg := (((h.pow 4).mul_left 13).add ((h.pow 2).mul_left 2)).sub (Int.ModEq.refl 3)
  have hm := h.add (Int.ModEq.refl t)
  exact ((hg.pow 2).add (((hm.sub (Int.ModEq.refl D)).mul_left 4).mul hg)).sub
    ((hm.pow 2).mul_left 12)

/-- At large primes any progression of step 48 works. -/
theorem large_prime_progression {ℓ : ℕ} (hl : 5 ≤ ℓ) (hp : ℓ.Prime)
    (ht : |t| = 1) (D a : ℤ) :
    ∃ n : ℤ, ¬ (ℓ:ℤ) ∣ (48*n+a) * primeForm t D (48*n+a) := by
  have hl' : 5 ≤ (ℓ:ℤ) := by exact_mod_cast hl
  have hp' := Nat.prime_iff_prime_int.mp hp
  have h48 : ¬ ℓ ∣ 48 := by exact_mod_cast not_dvd_48 hl' hp'
  have hg : Int.gcd (48:ℤ) (ℓ:ℤ) = 1 := by
    simpa [Int.gcd_def,Nat.Coprime] using (hp.coprime_iff_not_dvd.mpr h48).symm
  obtain ⟨u,v,he⟩ : ∃ u v : ℤ, 1 = 48*u+(ℓ:ℤ)*v := by
    have he := Int.gcd_eq_gcd_ab 48 ℓ
    rw [hg, Nat.cast_one] at he
    exact ⟨_,_,he⟩
  obtain ⟨x,hx,hF⟩ : ∃ x : ℤ, (x = 1 ∨ x = -1) ∧ ¬ (ℓ:ℤ) ∣ primeForm t D x := by
    rcases sign_witness hl' hp' ht D with h|h
    · exact ⟨1,Or.inl rfl,h⟩
    exact ⟨-1,Or.inr rfl,h⟩
  have hn : ¬ (ℓ:ℤ) ∣ x := by
    intro hh
    have h1 : (ℓ:ℤ) ∣ 1 := by rcases hx with rfl|rfl <;> simpa using hh
    have := Int.le_of_dvd (by decide : (0:ℤ)<1) h1
    omega
  have hr : 48*(u*(x-a))+a ≡ x [ZMOD (ℓ:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨v*(x-a),?_⟩
    linarith only [congrArg (fun z : ℤ => z*(x-a)) he]
  refine ⟨u*(x-a),fun h => ?_⟩
  exact (hp'.dvd_or_dvd ((hr.mul (primeForm_congr t D hr)).dvd_iff.mp h)).elim hn hF

/-- A single residue per sign accounts for both small primes. -/
def start (t : ℤ) : ℤ := if t = 1 then 31 else 5

theorem start_info (ht : |t| = 1) (hD : 4 ∣ D) :
    0 < start t ∧ 4 ∣ start t+t ∧ 48 ∣ primeForm t D (start t) ∧
    ¬ 2 ∣ start t * (primeForm t D (start t) / 48) ∧
    ¬ 3 ∣ start t * (primeForm t D (start t) / 48) := by
  rcases signs ht with rfl|rfl <;> norm_num [start,primeForm] <;> omega

theorem progression_sign (ht : |t| = 1) (n : ℤ) :
    4 ∣ (48*n+start t)+t := by
  rcases signs ht with rfl|rfl <;> norm_num [start] <;> omega

theorem progression_integral (ht : |t| = 1) (hD : 4 ∣ D) (n : ℤ) :
    48 ∣ primeForm t D (48*n+start t) := by
  have hh : 48*n+start t ≡ start t [ZMOD 48] := Int.modEq_iff_dvd.mpr ⟨-n, by ring⟩
  exact (primeForm_congr t D hh).dvd_iff.mpr (start_info ht hD).2.2.1

/-- The simultaneous prime-values problem has no local obstruction.
This is a statement about integer values, independent of irreducibility
or any conjecture on the distribution of primes. -/
theorem no_fixed_prime (ht : |t| = 1) (hD : 4 ∣ D) {ℓ : ℕ} (hp : ℓ.Prime) :
    ∃ n : ℤ, ¬ (ℓ:ℤ) ∣ (48*n+start t) * (primeForm t D (48*n+start t) / 48) := by
  by_cases hl : 5 ≤ ℓ
  · obtain ⟨n,hn⟩ := large_prime_progression hl hp ht D (start t)
    refine ⟨n,fun h => hn ?_⟩
    have hh := dvd_mul_of_dvd_right h (48:ℤ)
    rw [mul_left_comm,Int.mul_ediv_cancel' (progression_integral ht hD n)] at hh
    exact hh
  have hs : ℓ = 2 ∨ ℓ = 3 := by
    have := hp.two_le
    have h4 : ℓ ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hp)
    omega
  refine ⟨0,?_⟩
  rcases hs with rfl|rfl
  · simpa using (start_info ht hD).2.2.2.1
  simpa using (start_info ht hD).2.2.2.2

end
end GrossCrossings.Directional.DelayCorrection
