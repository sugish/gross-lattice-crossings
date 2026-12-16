import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jumps of the proposed formula at the lower end of the spectrum

The formula counts primes strictly below its moving boundaries.
This file proves properties of the formula. Its identification with
a limiting measure is external.
-/
namespace GrossCrossings.Directional.Tail

noncomputable section

inductive Row
| q13 | q17 | q19 | q23 | seven17
deriving DecidableEq

open Row

def residue : Row → ℕ
  | q13 => 13 | q17 => 17 | q19 => 19 | q23 => 23 | seven17 => 17

/-- Multiplying the five cutoff locations by 75 clears all denominators. -/
def coeff : Row → ℕ
  | q13 => 25 | q17 => 75 | q19 => 15 | q23 => 3 | seven17 => 21

def Good (i : Row) (q : ℕ) : Prop := q.Prime ∧ q % 24 = residue i

def point (i : Row) (q : ℕ) : ℝ := ((coeff i*q : ℕ) : ℝ)/75

def slope (x : ℝ) : ℝ := 1/6+1/(6*x)

theorem locations (q : ℕ) :
    point q13 q = (q:ℝ)/3 ∧ point q17 q = (q:ℝ) ∧
    point q19 q = (q:ℝ)/5 ∧ point q23 q = (q:ℝ)/25 ∧
    point seven17 q = 7*(q:ℝ)/25 := by
  simp only [point, coeff]
  push_cast
  constructor <;> repeat' first | constructor | ring

variable {i j : Row} {q r : ℕ} {x y : ℝ}

private theorem coeff_bounds (i : Row) : 1 ≤ coeff i ∧ coeff i ≤ 75 := by
  cases i <;> decide

/-- Cancellation using primality works even between the two rows for 17. -/
theorem point_injective (hq : Good i q) (hr : Good j r)
    (hx : 20 < point i q) (he : point i q = point j r) : i = j ∧ q = r := by
  have hsize : 20 < q := by
    by_contra! hs
    have hu : ((coeff i*q : ℕ) : ℝ) ≤ 75*20 := by
      exact_mod_cast Nat.mul_le_mul (coeff_bounds i).2 hs
    unfold point at hx
    linarith
  unfold point at he
  have hmul : coeff i*q = coeff j*r := by
    exact_mod_cast (div_left_inj' (by norm_num : (75:ℝ) ≠ 0)).mp he
  have hdiv : q ∣ coeff j*r := hmul ▸ dvd_mul_left q (coeff i)
  have hqr : q = r := by
    rcases hq.1.dvd_mul.mp hdiv with hd|hd
    · have hc : coeff j ∣ 3*(5*(5*7)) := by cases j <;> decide
      have hbad := hd.trans hc
      simp only [hq.1.dvd_mul] at hbad
      rcases hbad with h|h|h|h <;>
        have := Nat.le_of_dvd (by decide) h <;> omega
    exact (Nat.dvd_prime_two_le hr.1 hq.1.two_le).mp hd
  subst r
  have hh := Nat.eq_of_mul_eq_mul_right hq.1.pos hmul
  refine ⟨?_,rfl⟩
  cases i <;> cases j <;> simp_all only [coeff] <;> norm_num at *

theorem slope_injective (hq : Good i q) (hr : Good j r)
    (hx : 20 < point i q) (he : slope (point i q) = slope (point j r)) :
    i = j ∧ q = r := by
  apply point_injective hq hr hx
  unfold slope at he
  have hw := add_left_cancel he
  simp only [one_div, inv_inj] at hw
  linarith

/-- The prime subsequences really are infinite in every row. -/
theorem arbitrarily_large (i : Row) (T : ℝ) : ∃ q : ℕ, Good i q ∧ T < point i q := by
  obtain ⟨n,hn⟩ := exists_nat_gt (75*T)
  have hco : Nat.Coprime (residue i) 24 := by cases i <;> decide
  obtain ⟨q,hq,hprime,hm⟩ := Nat.forall_exists_prime_gt_and_modEq n (by decide) hco
  have hres : residue i < 24 := by cases i <;> decide
  refine ⟨q,⟨hprime, Eq.trans hm (Nat.mod_eq_of_lt hres)⟩,?_⟩
  have he : n ≤ coeff i*q := by
    simpa using Nat.mul_le_mul (coeff_bounds i).1 hq.le
  have ho : (n:ℝ) ≤ ((coeff i*q : ℕ):ℝ) := by exact_mod_cast he
  unfold point
  linarith

def startsBefore (i : Row) (x : ℝ) : Set ℕ := {q | Good i q ∧ point i q < x}
def count (i : Row) (x : ℝ) : ℕ := (startsBefore i x).ncard
def piLT (r : ℕ) (z : ℝ) : ℕ := {q : ℕ | q.Prime ∧ q%24=r ∧ (q:ℝ)<z}.ncard

/-- Spell out the strict cutoff for each row. -/
theorem counts (x : ℝ) :
    count q13 x = piLT 13 (3*x) ∧ count q17 x = piLT 17 x ∧
    count q19 x = piLT 19 (5*x) ∧ count q23 x = piLT 23 (25*x) ∧
    count seven17 x = piLT 17 (25*x/7) := by
  unfold count piLT
  repeat' constructor
  all_goals
    congr 1
    ext q
    obtain ⟨ha,hb,hc,hd,he⟩ := locations q
    simp only [startsBefore, Good, residue, Set.mem_ofPred_eq, and_assoc, ha,hb,hc,hd,he]
  all_goals repeat' apply and_congr_right; intro
  all_goals constructor <;> intro <;> linarith

private theorem finite_starts (i : Row) (x : ℝ) : (startsBefore i x).Finite := by
  obtain ⟨n,hn⟩ := exists_nat_gt (75*x)
  refine (Set.finite_Iio n).subset ?_
  intro r hr
  have h : ((coeff i*r : ℕ):ℝ) / 75 < x := hr.2
  have hh : coeff i*r < n := by
    exact_mod_cast (show ((coeff i*r : ℕ):ℝ) < n by linarith)
  exact lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right r (coeff_bounds i).1) hh

private theorem sep (hxy : point j q < y) (hy : y ≤ point i r + 1/75) :
    point j q ≤ point i r := by
  unfold point at *
  have h : coeff j*q < coeff i*r + 1 := by
    exact_mod_cast (show ((coeff j*q : ℕ):ℝ) < ((coeff i*r : ℕ):ℝ)+1 by linarith)
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ h) (by norm_num)

/-- On the right of a cutoff, exactly one prime in exactly one row enters. -/
theorem count_step (hq : Good i q) (hx : 20 < point i q)
    (hy : point i q < y) (hz : y ≤ point i q + 1/75) (j : Row) :
    count j y = count j (point i q) + if j=i then 1 else 0 := by
  have slice : ∀ r ∈ startsBefore j y, r ∈ startsBefore j (point i q) ∨ (j=i ∧ r=q) := by
    rintro r ⟨hr,h⟩
    rcases (sep h hz).lt_or_eq with hl|he
    · exact Or.inl ⟨hr,hl⟩
    · obtain ⟨h₁,h₂⟩ := point_injective hq hr hx he.symm
      exact Or.inr ⟨h₁.symm,h₂.symm⟩
  have sub : startsBefore j (point i q) ⊆ startsBefore j y :=
    fun _ h => ⟨h.1,h.2.trans hy⟩
  unfold count
  by_cases he : j=i
  · subst j
    have eq : startsBefore i y = insert q (startsBefore i (point i q)) := by
      ext r
      constructor
      · intro hr
        rcases slice r hr with h | ⟨_,h⟩
        · exact Or.inr h
        · exact Or.inl h
      · rintro (rfl|h)
        · exact ⟨hq,hy⟩
        · exact sub h
    rw [eq, Set.ncard_insert_of_notMem (fun h => (lt_irrefl _ h.2)) (finite_starts _ _),
      if_pos rfl]
  · have eq : startsBefore j y = startsBefore j (point i q) :=
      Set.Subset.antisymm (fun r hr => (slice r hr).resolve_right (fun h => he h.1)) sub
    rw [eq,if_neg he,add_zero]


/-- Ordinary and extended cutoffs on the 17 class. -/
def N (x : ℝ) := count q13 x + count q17 x + count q19 x + count q23 x
def N' (x : ℝ) := count q13 x + count seven17 x + count q19 x + count q23 x
def M (x : ℝ) := count seven17 x - count q17 x

def weight (n : ℕ) : ℝ := (1/2:ℝ)^(9+n)
def mass (x : ℝ) := weight (N x) + weight (N' x)

/-- This is the strict prime-count formula from the paper. -/
theorem mass_formula (x : ℝ) :
    mass x =
      (1/2:ℝ)^(9 + (piLT 13 (3*x)+piLT 17 x+piLT 19 (5*x)+piLT 23 (25*x))) *
      (1+(1/2:ℝ)^(piLT 17 (25*x/7)-piLT 17 x)) := by
  have hle : count q17 x ≤ count seven17 x := by
    apply Set.ncard_le_ncard _ (finite_starts _ _)
    rintro q ⟨hq,hcut⟩
    obtain ⟨_,h₁,_,_,h₂⟩ := locations q
    rw [h₁] at hcut
    exact ⟨hq, by rw [h₂]; linarith only [hcut,Nat.cast_nonneg (α := ℝ) q]⟩
  have hsum : N' x = N x + M x := by unfold N N' M; omega
  obtain ⟨ha,hb,hc,hd,he⟩ := counts x
  rw [mass, hsum, weight, weight, ← add_assoc, pow_add, N, M, ha,hb,hc,hd,he]
  ring

def dropAt (i : Row) (x : ℝ) : ℝ :=
  match i with
  | q17 => weight (N x)/2
  | seven17 => weight (N' x)/2
  | _ => mass x/2

theorem drop_pos (i : Row) (x : ℝ) : 0 < dropAt i x := by
  cases i <;> simp only [dropAt, mass, weight] <;> positivity

theorem step_counts (hq : Good i q) (hx : 20 < point i q)
    (hy : point i q < y) (hz : y ≤ point i q + 1/75) :
    N y = N (point i q) + (if i = seven17 then 0 else 1) ∧
    N' y = N' (point i q) + (if i = q17 then 0 else 1) := by
  unfold N N'
  rw [count_step hq hx hy hz q13,count_step hq hx hy hz q17,
      count_step hq hx hy hz q19,count_step hq hx hy hz q23,count_step hq hx hy hz seven17]
  cases i <;> simp <;> omega

private theorem weight_step (n : ℕ) : weight (n+1) = weight n/2 := by
  unfold weight
  rw [← add_assoc, pow_succ]
  ring

/-- As x increases the cutoff slope decreases. The value at the cutoff
itself is the larger one, since prime counts use strict inequalities. -/
theorem jump_exact (hq : Good i q) (hx : 20 < point i q)
    (hy : point i q < y) (hz : y ≤ point i q + 1/75) :
    mass (point i q) - mass y = dropAt i (point i q) := by
  obtain ⟨h₁,h₂⟩ := step_counts hq hx hy hz
  unfold mass
  rw [h₁,h₂]
  cases i <;> simp only [dropAt,mass,ite_true,ite_false,reduceCtorEq,
      add_zero, weight_step] <;> ring

def IsJump (x : ℝ) : Prop :=
  ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∀ y, x < y → y ≤ x+η → mass x - mass y = δ

theorem jump_at_point (hq : Good i q) (hx : 20 < point i q) :
    IsJump (point i q) :=
  ⟨dropAt i (point i q), 1/75, drop_pos _ _, by norm_num,
    fun _ hy hz => jump_exact hq hx hy hz⟩

private theorem flat (hx : 20 < x)
    (hoff : ¬∃ i q, Good i q ∧ point i q = x)
    (hy : x < y) (hz : 75*y ≤ (⌊75*x⌋₊:ℝ)+1) (i : Row) :
    count i y = count i x := by
  have eq : startsBefore i y = startsBefore i x := by
    apply Set.Subset.antisymm
    · rintro r ⟨hr,hle⟩
      have hnr : (coeff i*r:ℕ) ≤ ⌊75*x⌋₊ := by
        unfold point at hle
        have he : ((coeff i*r:ℕ):ℝ) < (⌊75*x⌋₊:ℝ)+1 := by linarith
        have : coeff i*r < ⌊75*x⌋₊+1 := by exact_mod_cast he
        omega
      have hrx : point i r ≤ x := by
        have h := (Nat.cast_le (α := ℝ)).mpr hnr
        unfold point
        linarith [Nat.floor_le (show 0 ≤ 75*x by linarith)]
      exact ⟨hr,hrx.lt_of_ne (fun e => hoff ⟨i,r,hr,e⟩)⟩
    · exact fun _ h => ⟨h.1,h.2.trans hy⟩
  rw [count,count,eq]

/-- The five prime families exhaust the jumps of this explicit formula. -/
theorem jump_iff (hx : 20 < x) :
    IsJump x ↔ ∃ i q, Good i q ∧ point i q = x := by
  constructor
  · rintro ⟨δ,η,hδ,hη,h⟩
    by_contra hoff
    have hfloor := Nat.lt_floor_add_one (75*x)
    let y := min (x+η) (((⌊75*x⌋₊:ℝ)+1)/75)
    have hy : x < y := lt_min (by linarith) (by linarith)
    have hz : 75*y ≤ (⌊75*x⌋₊:ℝ)+1 := by
      have he : y ≤ ((⌊75*x⌋₊:ℝ)+1)/75 := min_le_right _ _
      linarith
    have hmass : mass y = mass x := by
      simp only [mass, N, N', flat hx hoff hy hz]
    have he := h y hy (min_le_left _ _)
    linarith
  · rintro ⟨i,q,hq,rfl⟩
    exact jump_at_point hq hx

/-- At each jump the originating row and prime are unique. -/
theorem unique_event (hx : 20 < x) :
    IsJump x ↔ ∃! a : Row × ℕ, Good a.1 a.2 ∧ point a.1 a.2 = x := by
  rw [jump_iff hx]
  constructor
  · rintro ⟨i,q,hq,rfl⟩
    refine ⟨(i,q),⟨hq,rfl⟩,?_⟩
    rintro ⟨j,r⟩ ⟨hr,he⟩
    obtain ⟨hi,hqr⟩ := point_injective hq hr hx he.symm
    exact Prod.ext hi.symm hqr.symm
  · rintro ⟨a,⟨hg,he⟩,_⟩
    exact ⟨_,_,hg,he⟩

end
end GrossCrossings.Directional.Tail
