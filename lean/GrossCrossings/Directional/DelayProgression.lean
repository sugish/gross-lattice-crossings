import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Candidate indices in a prescribed residue class

The arithmetic progression has step −4q. Imposing a class modulo
4B cuts out precisely one class of indices modulo B / gcd(q,B)
whenever it is soluble. No squarefreeness hypothesis is needed.
-/

namespace GrossCrossings.Directional.DelayProgression
noncomputable section

variable {X c q B j₀ j m a N : ℤ}

/-- The congruence is soluble exactly when its right side meets the
gcd condition. The Bézout identity gives a signed solution. -/
theorem soluble_iff :
    (∃ j : ℤ, 4*B ∣ X-4*q*j-c) ↔ 4*(q.gcd B : ℤ) ∣ X-c := by
  constructor
  · rintro ⟨j,hj⟩
    have h₁ := (mul_dvd_mul_left (4:ℤ) (Int.gcd_dvd_right q B)).trans hj
    have h₂ := dvd_mul_of_dvd_left (mul_dvd_mul_left (4:ℤ) (Int.gcd_dvd_left q B)) j
    rw [show X-c = (X-4*q*j-c)+4*q*j by ring]
    exact dvd_add h₁ h₂
  rintro ⟨k,hk⟩
  refine ⟨q.gcdA B*k,q.gcdB B*k,?_⟩
  rw [Int.gcd_eq_gcd_ab] at hk
  linear_combination hk

/-- Remove the common factor without assuming that q is a unit
modulo B. -/
theorem period_dvd (hB : 0 < B) {u : ℤ} :
    B ∣ q*u ↔ B/(q.gcd B : ℤ) ∣ u := by
  have hg : (q.gcd B : ℤ) ≠ 0 := by
    intro he
    have h := Int.gcd_dvd_right q B
    rw [he, zero_dvd_iff] at h
    exact hB.ne' h
  have hb := Int.mul_ediv_cancel' (Int.gcd_dvd_right q B)
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨q.gcdA B*k+q.gcdB B*u,?_⟩
    apply mul_left_cancel₀ hg
    rw [← mul_assoc, hb, Int.gcd_eq_gcd_ab]
    linear_combination q.gcdA B*hk
  rintro ⟨k,rfl⟩
  obtain ⟨v,hv⟩ := Int.gcd_dvd_left q B
  refine ⟨v*k,?_⟩
  linear_combination (B/(q.gcd B : ℤ)*k)*hv + v*k*hb

/-- All solutions form one residue class with exact period B/g. -/
theorem solution_iff (hB : 0 < B) (h₀ : 4*B ∣ X-4*q*j₀-c) :
    4*B ∣ X-4*q*j-c ↔ B/(q.gcd B : ℤ) ∣ j-j₀ := by
  obtain ⟨k₀,hk₀⟩ := h₀
  rw [← period_dvd hB]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k₀-k,by linarith only [hk,hk₀]⟩
  rintro ⟨k,hk⟩
  exact ⟨k₀-k,by linarith only [hk,hk₀]⟩

/-- The progression in the indices and its image in the candidate
discriminants. Increasing the index by one period decreases N. -/
theorem progression_iff (hB : 0 < B) (h₀ : 4*B ∣ X-4*q*j₀-c) :
    4*B ∣ X-4*q*j-c ↔
      ∃ k : ℤ, j = j₀ + B/(q.gcd B : ℤ)*k ∧
        X-4*q*j = X-4*q*j₀ - (4*q*(B/(q.gcd B : ℤ)))*k := by
  rw [solution_iff hB h₀]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,by linarith only [hk],?_⟩
    linear_combination -(4*q)*hk
  rintro ⟨k,hk,_⟩
  exact ⟨k,by linarith only [hk]⟩

theorem positive_step (hB : 0 < B) (hq : 0 < q) :
    0 < B/(q.gcd B : ℤ) ∧ 0 < 4*q*(B/(q.gcd B : ℤ)) := by
  have h := Int.ediv_pos_of_pos_of_dvd hB (Int.natCast_nonneg _) (Int.gcd_dvd_right q B)
  exact ⟨h,mul_pos (by omega) h⟩

/-- Coprimality with the new step follows from the two initial unit
conditions. -/
theorem primitive_step (hx : IsCoprime X (4*q)) (hc : IsCoprime c (4*B))
    (h : 4*B ∣ X-4*q*j-c) :
    IsCoprime (X-4*q*j) (4*q*(B/(q.gcd B : ℤ))) := by
  obtain ⟨v,hv⟩ := h
  have h₁ : IsCoprime (X-4*q*j) (4*q) := by
    simpa only [mul_neg,sub_eq_add_neg] using hx.add_mul_left_left (-j)
  have h₂ : IsCoprime (X-4*q*j) (4*B) := by
    rw [show X-4*q*j = c+4*B*v by linarith only [hv]]
    exact hc.add_mul_left_left v
  exact h₁.mul_right (h₂.of_isCoprime_of_dvd_right
    ((Int.ediv_dvd_of_dvd (Int.gcd_dvd_right q B)).trans (dvd_mul_left _ _)))

/-- The forced square has the explicit root a. The identity works
for every divisor of q, with no primality or oddness needed. -/
theorem forced_square {ℓ : ℕ} (hℓ : (ℓ:ℤ) ∣ q)
    (hn : N = 3*q^2+(m-4*j)*q-a^2) :
    -(N : ZMod ℓ) = (a : ZMod ℓ)^2 ∧ IsSquare (-(N : ZMod ℓ)) := by
  have hq := (ZMod.intCast_zmod_eq_zero_iff_dvd q ℓ).mpr hℓ
  have he : -(N : ZMod ℓ) = (a : ZMod ℓ)^2 := by
    rw [hn]
    push_cast
    rw [hq]
    simp
  exact ⟨he,(a : ZMod ℓ),by rw [he,sq]⟩

/-- Exact count on an arbitrary half-open integer interval, including
the empty interval and negative endpoints. The floor quotient is the
Euclidean quotient by the positive period. -/
theorem interval_count (hB : 0 < B) (h₀ : 4*B ∣ X-4*q*j₀-c) (u v : ℤ) :
    let P := B/(q.gcd B : ℤ)
    ((Finset.Ioc u v).filter (fun j : ℤ => 4*B ∣ X-4*q*j-c)).card =
      ((v-j₀)/P - (u-j₀)/P).toNat := by
  let P := B/(q.gcd B : ℤ)
  have hp : 0 < P :=
    Int.ediv_pos_of_pos_of_dvd hB (Int.natCast_nonneg _) (Int.gcd_dvd_right q B)
  have bound (k : ℤ) :
      k ∈ Finset.Ioc ((u-j₀)/P) ((v-j₀)/P) ↔ j₀+P*k ∈ Finset.Ioc u v := by
    rw [Finset.mem_Ioc,Finset.mem_Ioc,Int.ediv_lt_iff_lt_mul hp,
      Int.le_ediv_iff_mul_le hp,mul_comm k P]
    omega
  dsimp only
  rw [← Int.card_Ioc]
  symm
  apply Finset.card_bij (fun k _ => j₀+P*k)
  · intro k hk
    exact Finset.mem_filter.mpr ⟨(bound k).mp hk,
      (solution_iff hB h₀).mpr ⟨k,by simp [P]⟩⟩
  · intro k _ l _ he
    exact mul_left_cancel₀ hp.ne' (add_left_cancel he)
  intro j hj
  obtain ⟨hin,hd⟩ := Finset.mem_filter.mp hj
  obtain ⟨k,hk⟩ := (solution_iff hB h₀).mp hd
  have he : j₀+P*k=j := by rw [show P*k=j-j₀ from hk.symm]; omega
  exact ⟨k,(bound k).mpr (by rwa [he]),he⟩

end
end GrossCrossings.Directional.DelayProgression
