import GrossCrossings.Directional.PartnerPresence
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Actual partners in a sharp window

The count includes every integer representative of the partner numerator
and the integer multiplicity of its determinant. The same argument covers
windows longer than a source period. The weights handle any restriction
to unit source numerators.
-/

namespace GrossCrossings.Directional.PartnerIncidence

open Finset PartnerPresence
noncomputable section

def gap (D E j : ℕ) (n : ℤ) : ℤ := (E:ℤ)*j - (D:ℤ)*n

def gaps (a b X : ℝ) : Finset ℤ := Ioc ⌊a*X⌋ ⌊b*X⌋

def numerators (a b X : ℝ) (D E j : ℕ) : Finset ℤ :=
  (Ico ⌈((E:ℝ)*j-b*X)/D⌉ ⌈((E:ℝ)*j-a*X)/D⌉).filter fun n => Int.gcd n E = 1

def K (S : Finset ℕ) (m : ℕ → ℕ) (a b X : ℝ) (D j : ℕ) : ℕ :=
  ∑ E ∈ S.filter (Nat.Coprime D), m E * (numerators a b X D E j).card

def mean (S : Finset ℕ) (m : ℕ → ℕ) (a b X : ℝ) (D : ℕ) : ℝ :=
  (b-a)*X/D * ∑ E ∈ S.filter (Nat.Coprime D), (m E : ℝ)*Nat.totient E/E

variable {D E j k : ℕ} {n r : ℤ} {a b X : ℝ}

theorem mem_gaps : n ∈ gaps a b X ↔ a*X < (n:ℝ) ∧ (n:ℝ) ≤ b*X := by
  rw [gaps,mem_Ioc,Int.floor_lt,Int.le_floor]

theorem mem_numerators (hD : 0 < D) :
    n ∈ numerators a b X D E j ↔ Int.gcd n E = 1 ∧
      a*X < (gap D E j n : ℝ) ∧ (gap D E j n : ℝ) ≤ b*X := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  rw [numerators,mem_filter,mem_Ico,Int.ceil_le,Int.lt_ceil,lt_div_iff₀ hd,
    div_le_iff₀ hd,gap]
  push_cast
  constructor
  · rintro ⟨⟨h₁,h₂⟩,hg⟩
    exact ⟨hg,by linarith only [h₂],by linarith only [h₁]⟩
  · rintro ⟨hg,h₁,h₂⟩
    exact ⟨⟨by linarith only [h₂],by linarith only [h₁]⟩,hg⟩

/-- Equal signed gaps force both the residue and the actual integer
representative, without a smallness condition on the gap interval. -/
theorem gap_inj (hc : D.Coprime E) (hj : j < D) (hk : k < D)
    (h : gap D E j n = gap D E k r) : j = k ∧ n = r := by
  have hD : 0 < D := by omega
  have hd : (0:ℤ) < D := by omega
  have hc' : IsCoprime (D:ℤ) (E:ℤ) := by
    refine ⟨D.gcdA E,D.gcdB E,?_⟩
    have hbez := Nat.gcd_eq_gcd_ab D E
    rw [hc.gcd_eq_one,Nat.cast_one] at hbez
    linarith only [hbez]
  unfold gap at h
  have hjk : (j:ℤ) ≡ (k:ℤ) [ZMOD D] :=
    Int.modEq_iff_dvd.mpr (hc'.dvd_of_dvd_mul_left ⟨r-n, by linarith only [h]⟩)
  change (j:ℤ) % D = (k:ℤ) % D at hjk
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at hjk
  have hjk' : j = k := by omega
  subst k
  exact ⟨rfl,mul_left_cancel₀ hd.ne' (by linarith only [h])⟩

theorem sum_numerators_le (hc : D.Coprime E) :
    (∑ j ∈ range D, (numerators a b X D E j).card) ≤ (gaps a b X).card := by
  let rows := (range D).sigma (numerators a b X D E)
  let f : (Σ _ : ℕ, ℤ) → ℤ := fun p => gap D E p.1 p.2
  have hm : Set.MapsTo f rows (gaps a b X) := by
    rintro ⟨j,n⟩ hp
    obtain ⟨hj,hn⟩ := mem_sigma.mp hp
    have hd : 0 < D := lt_of_le_of_lt (Nat.zero_le j) (mem_range.mp hj)
    exact mem_gaps.mpr ((mem_numerators hd).mp hn).2
  have hi : Set.InjOn f rows := by
    rintro ⟨j,n⟩ hp ⟨k,r⟩ hq he
    have hj := mem_range.mp (mem_sigma.mp hp).1
    have hk := mem_range.mp (mem_sigma.mp hq).1
    obtain ⟨hjk,hnr⟩ := gap_inj hc hj hk he
    change j = k at hjk
    change n = r at hnr
    subst k
    subst r
    rfl
  have hle := card_le_card_of_injOn f hm hi
  rw [show rows = (range D).sigma (numerators a b X D E) from rfl,card_sigma] at hle
  exact hle


/-- Exact incidence upper bound, including multiplicities on the partner side. -/
theorem sum_K_le (S : Finset ℕ) (m : ℕ → ℕ) (a b X : ℝ) (D : ℕ) :
    (∑ j ∈ range D, K S m a b X D j) ≤
      (⌊b*X⌋-⌊a*X⌋).toNat * ∑ E ∈ S, m E := by
  unfold K
  rw [sum_comm,← Int.card_Ioc]
  calc
    _ ≤ ∑ E ∈ S.filter (Nat.Coprime D), (gaps a b X).card * m E := by
      apply sum_le_sum
      intro E hE
      rw [← mul_sum,mul_comm (gaps a b X).card]
      exact Nat.mul_le_mul_left _ (sum_numerators_le (mem_filter.mp hE).2)
    _ ≤ ∑ E ∈ S, (gaps a b X).card * m E :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := by rw [← mul_sum]; rfl

/-- For nonnegative endpoints, the exact number of gaps is at most bX.
The proof does not assume a positive integer exists in the gap interval. -/
theorem gap_bound (ha : 0 ≤ a*X) (hb : 0 ≤ b*X) :
    ((⌊b*X⌋-⌊a*X⌋).toNat : ℝ) ≤ b*X := by
  have ha' := Int.floor_nonneg.mpr ha
  have hb' := Int.floor_nonneg.mpr hb
  rw [← Int.cast_natCast (R := ℝ)]
  exact (Int.cast_le.mpr (show ((⌊b*X⌋-⌊a*X⌋).toNat : ℤ) ≤ ⌊b*X⌋ by omega)).trans
    (Int.floor_le _)

theorem sum_K_le_real (S : Finset ℕ) (m : ℕ → ℕ) (D : ℕ)
    (ha : 0 ≤ a*X) (hb : 0 ≤ b*X) :
    (∑ j ∈ range D, (K S m a b X D j : ℝ)) ≤ b*X * ∑ E ∈ S, (m E : ℝ) := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (sum_K_le S m a b X D)
  rw [Nat.cast_sum,Nat.cast_mul,Nat.cast_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_right (gap_bound ha hb) (by positivity))

/-- Apply Cauchy on each source grid before combining the grids. -/
theorem occupied_grid (S : Finset ℕ) (m : ℕ → ℕ) (D : ℕ) (w : ℕ → ℝ)
    (ha : 0 ≤ a*X) (hb : 0 ≤ b*X) :
    (occupied (range D) (K S m a b X D) w)^2 ≤
      (∑ j ∈ range D, w j ^ 2) * (b*X * ∑ E ∈ S, (m E : ℝ)) := by
  exact (occupied_sq_le _ _ _).trans (mul_le_mul_of_nonneg_left
    (sum_K_le_real S m D ha hb) (sum_nonneg (fun _ _ => sq_nonneg _)))

/-- A conditional bound for the occupied weight. The input C may
depend on the scale, and represents the common factor in the grid
second-norm bound on the weights. -/
theorem occupied_sum (S : Finset ℕ) (m : ℕ → ℕ) (w : ℕ → ℕ → ℝ)
    (ha : 0 ≤ a*X) (hb : 0 ≤ b*X) {C : ℝ} (hC : 0 ≤ C)
    (hgrid : ∀ D ∈ S, (∑ j ∈ range D, (w D j)^2) ≤ (C * (m D : ℝ)^2)^2) :
    (∑ D ∈ S, occupied (range D) (K S m a b X D) (w D)) ≤
      C * (∑ D ∈ S, (m D : ℝ)^2) * Real.sqrt (b*X * ∑ E ∈ S, (m E : ℝ)) := by
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro D hD
  have hbase : 0 ≤ b*X * ∑ E ∈ S, (m E : ℝ) :=
    mul_nonneg hb (sum_nonneg (fun _ _ => Nat.cast_nonneg _))
  have hsq := (occupied_grid S m D (w D) ha hb).trans
    (mul_le_mul_of_nonneg_right (hgrid D hD) hbase)
  have hs := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)] at hs
  exact (le_abs_self _).trans hs

end
end GrossCrossings.Directional.PartnerIncidence
