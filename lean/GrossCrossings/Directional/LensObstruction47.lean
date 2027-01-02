import GrossCrossings.Directional.LensCartan47Digits
import GrossCrossings.Directional.LensContradiction47
import GrossCrossings.Directional.LensTwoCarriesGeneral47

/-! # The Cartan obstruction for a single carry in the high block

The only integral equations needed are at p−2 and 2p−3. The upper
blocks u−1 and c−1 can be arbitrary, provided their binomial has
valuation exactly one. The theorem concerns coefficient equations.
-/

namespace GrossCrossings.Directional.LensObstruction47

open LensPeriod47 LensContradiction47 LensCartan47 LensTwoCarriesGeneral47
open LensLucas47 (w L)

variable {p u c A : ℕ}

/-- A single upper-block carry excludes both endpoint cases. -/
theorem interior (hu : 0 < u) (hc : u ≤ c)
    (hv : padicValNat p ((c-1).choose (u-1)) = 1) :
    2 ≤ u ∧ u < c := by
  constructor
  · by_contra hh
    have he : u = 1 := by omega
    simp [he] at hv
  · by_contra hh
    have he : c = u := by omega
    simp [he] at hv

/-- In the general family b = (c−u)p²−p+1 is the second exponent.
The argument only uses the p-th Cartan equation on f. -/
theorem pair (hp : p.Prime) (h3 : 3 ≤ p) (hu : 0 < u) (hc : u ≤ c)
    (hv : padicValNat p ((c-1).choose (u-1)) = 1) (f g : ℕ → ℤ)
    (hf : ∀ i, i ≤ p^2-1 →
      P1Raw p (u*p^2-1) ((c-u)*p^2-p+1) (c*p^2-p+1) (red p f) i)
    (hs : PpRaw p (u*p^2-1) ((c-u)*p^2-p+1) (c*p^2-p+1) (red p f))
    (hg : ∀ i, i ≤ p^2-1 →
      P1Raw p (u*p^2-1) ((c-u)*p^2-p+1) (c*p^2-p+1) (red p g) i)
    (h₁ : Lift p (u*p^2-1) (c*p^2-p+1) f g (p-2))
    (h₂ : Lift p (u*p^2-1) (c*p^2-p+1) f g (2*p-3)) : False := by
  obtain ⟨hu',hc'⟩ := interior hu hc hv
  have hpu : 2*p^2 ≤ u*p^2 := Nat.mul_le_mul_right _ hu'
  have hpc : u*p^2+p^2 ≤ c*p^2 := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hc'
  have hsq : p ≤ p^2 := Nat.le_self_pow (by decide) _
  let r := (c-u+1)*p^2-1
  have hr : r = c*p^2-u*p^2+p^2-1 := by
    unfold r
    rw [Nat.succ_mul, Nat.mul_sub_right_distrib]
  have hL : L p = p^2+p-2 := by
    unfold L w
    rw [Nat.sub_mul, one_mul, mul_add, ← pow_two, mul_comm p 2]
    omega
  have hn : p^2 ∣ (u*p^2-1)+1 := by
    rw [Nat.sub_add_cancel (by omega)]
    exact dvd_mul_left _ _
  have hr₀ : p^2 ∣ r+1 := by
    unfold r
    rw [Nat.sub_add_cancel (by rw [Nat.succ_mul, Nat.mul_sub_right_distrib]; omega)]
    exact dvd_mul_left _ _
  have hw : w p*p ≤ u*p^2-1 := by
    unfold w
    rw [Nat.sub_mul, one_mul, ← pow_two]
    omega
  have hb : (c-u)*p^2-p+1 = r-L p := by
    rw [Nat.mul_sub_right_distrib]
    omega
  have hk : c*p^2-p+1 = (u*p^2-1)+((c-u)*p^2-p+1)+1 := by
    rw [Nat.mul_sub_right_distrib]
    omega
  rw [hk, hb] at hf hs hg
  have hpow : p ∣ p^2 := by rw [pow_two]; exact dvd_mul_right _ _
  have to_first (a : ℕ → ZMod p)
      (ha : ∀ i, i ≤ p^2-1 → P1Raw p (u*p^2-1) (r-L p) ((u*p^2-1)+(r-L p)+1) a i) :
      First p a := by
    intro i hi
    exact relation_of_dvd hp a (hpow.trans hn) (hpow.trans hr₀)
      (Nat.ModEq.refl (L p)) (by omega) (by unfold w; omega) (ha i hi)
  exact clash hp h3 f g (to_first _ hf)
    (sum_zero_of_dvd hp h3 _ hn hr₀ (Nat.ModEq.refl (L p)) hw (by omega) hs)
    (to_first _ hg) h₁ h₂ (pair_residues hp h3 hu hc hv)

/-- All prime powers of exponent A ≥ 3. -/
theorem power (hp : p.Prime) (h3 : 3 ≤ p) (hA : 3 ≤ A) (f g : ℕ → ℤ)
    (hf : ∀ i, i ≤ p^2-1 →
      P1Raw p (p^A-1) (p^A-1-(p^(A-1)+p-2)) (K p A) (red p f) i)
    (hs : PpRaw p (p^A-1) (p^A-1-(p^(A-1)+p-2)) (K p A) (red p f))
    (hg : ∀ i, i ≤ p^2-1 →
      P1Raw p (p^A-1) (p^A-1-(p^(A-1)+p-2)) (K p A) (red p g) i)
    (h : ∀ i, i < p^(A-1)+p-2 → Lift p (p^A-1) (K p A) f g i) : False := by
  obtain ⟨u,c,hu,hc,hv,he,he'⟩ := upper hp hA
  obtain ⟨_,hc'⟩ := interior hu hc hv
  have hpc : u*p^2+p^2 ≤ c*p^2 := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hc'
  have hsq : p ≤ p^2 := Nat.le_self_pow (by decide) _
  have hb : p^A-1-(p^(A-1)+p-2) = (c-u)*p^2-p+1 := by
    rw [Nat.mul_sub_right_distrib]
    omega
  have hk : K p A = c*p^2-p+1 := by rw [K, he']
  rw [hb, he, hk] at hf hs hg
  rw [he, hk] at h
  have hlarge : p ≤ p^(A-1) := Nat.le_self_pow (by omega) _
  exact pair hp h3 hu hc hv f g hf hs hg (h _ (by omega)) (h _ (by omega))

#print axioms pair
#print axioms power

end GrossCrossings.Directional.LensObstruction47
