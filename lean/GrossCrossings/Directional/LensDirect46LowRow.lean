import GrossCrossings.Directional.LensDirect46Low
import GrossCrossings.Directional.LensDirect46Bridge

/-! # The first surviving reflected coefficient in the short range -/

namespace GrossCrossings.Directional.LensDirect46.Low

open Finset LensData46 LensSpecial46

variable {p k j b i r : ℕ}

theorem bound (hp : p.Prime) (hk' : k ≤ p) :
    (p^2-1)*k+(p-1) < p^3 := by
  have hm := Nat.mul_le_mul_left (p^2-1) hk'
  rw [Nat.sub_mul (p^2) 1 p, Nat.one_mul] at hm
  have h₁ := Nat.mul_le_mul_right p (show 1 ≤ p^2 from Nat.pow_pos hp.pos)
  rw [Nat.one_mul] at h₁
  rw [pow_succ p 2]
  have := hp.pos
  omega

theorem width (hp : p.Prime) (k : ℕ) :
    (p^2-1)*k = p*(p-1)*k+(p-1)*k := by
  rw [← Nat.add_mul, pow_two, Nat.mul_sub, Nat.mul_one]
  have := Nat.le_mul_of_pos_left p hp.pos
  have := hp.one_lt
  rw [show p*p-1 = p*p-p+(p-1) by omega]

theorem formula (hp : p.Prime) (hb : b ≤ p-1) (hi : i = p*(p-1)*k+b) :
    t p i = (p-1)*k ∧ ∀ j, R p i j = (p-1)*k+b+1+(p-1)*j := by
  have ht : t p i = (p-1)*k := by
    have he : p*((p-1)*k+1) = p*(p-1)*k+p := by rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
    simpa using central_t hp.one_lt (s := k) (H := (p-1)*k+1) rfl (i := i)
      (r := p-1-b) (by rw [he]; have := hp.one_lt; omega) (Nat.sub_le _ _)
  refine ⟨ht, fun j => ?_⟩
  have hw : (p-1)*((p-1)*k)+(p-1)*k = p*(p-1)*k := by
    rw [← Nat.succ_mul, show (p-1).succ=p by have := hp.one_lt; omega, Nat.mul_assoc]
  unfold R
  rw [ht]
  omega

private theorem regular (hp : p.Prime) (hk : 1 ≤ k)
    (hr : 0 < r) (hr' : r < p^3) (hd : ¬ p^2 ∣ r) :
    (p:ℤ)^(k+1) ∣ (B (p^(k+2)) r : ℤ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hv : padicValNat p r < 2 := by
    by_contra! h
    exact hd ((padicValNat_dvd_iff_le hr.ne').mpr h)
  apply (B_dvd_iff hp hr (hr'.trans_le (Nat.pow_le_pow_right hp.pos (by omega)))).mpr
  omega

theorem before (hp : p.Prime) (hk : 1 ≤ k) (hk' : k ≤ p)
    (hb : b < p-1) (hi : i = p*(p-1)*k+b) :
    (p:ℤ)^(k+1) ∣ C p (k+2) i := by
  have h₀ := bound hp hk'
  rw [width hp] at h₀
  obtain ⟨ht,hR⟩ := formula hp hb.le hi
  unfold C
  apply dvd_sum
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  obtain ⟨hr,hr'⟩ := R_bounds p i hj'
  have hr'' : R p i j < p^3 := by omega
  by_cases hd : p^2 ∣ R p i j
  · have hu := B_dvd hp hr hr'' (by omega : k+3 ≤ (k+2)+1) (by omega)
    rw [hR] at hd
    rw [ht] at hj' ⊢
    have hc : (p:ℤ) ∣ (((p-1)*k).choose j : ℤ) :=
      Int.natCast_dvd_natCast.mpr (early_dvd hp hk hk' hb hj' hd)
    rw [pow_succ']
    exact mul_dvd_mul (dvd_mul_of_dvd_right hc _) hu
  · exact dvd_mul_of_dvd_right (regular hp hk hr hr'' hd) _

theorem endpoint (hp : p.Prime) (hk : 1 ≤ k) (hk' : k ≤ p)
    (hi : i = p*(p-1)*k+(p-1)) :
    ¬ (p:ℤ)^(k+1) ∣ C p (k+2) i := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp' := hp.one_lt
  have h₀ := bound hp hk'
  rw [width hp] at h₀
  obtain ⟨ht,hR⟩ := formula hp le_rfl hi
  have hk₀ : p-1 ≤ (p-1)*k := Nat.le_mul_of_pos_right _ hk
  have hindex : p-k ∈ range (t p i + 1) := mem_range.mpr (by omega)
  have hi' : i+1 < p^3 := by omega
  let T (j : ℕ) := (-1 : ℤ)^j * ((t p i).choose j : ℤ) * (B (p^(k+2)) (R p i j) : ℤ)
  have htail : (p:ℤ)^(k+1) ∣ ∑ j ∈ (range (t p i+1)).erase (p-k), T j := by
    apply dvd_sum
    intro j hj
    obtain ⟨hne,hmem⟩ := mem_erase.mp hj
    have hj' := Nat.le_of_lt_succ (mem_range.mp hmem)
    obtain ⟨hr,hr'⟩ := R_bounds p i hj'
    apply dvd_mul_of_dvd_right
    apply regular hp hk hr (hr'.trans_lt hi')
    intro hd
    rw [hR, Nat.add_assoc _ (p-1) 1, Nat.sub_add_cancel hp.pos] at hd
    exact hne (last_index hp hk hk' (by omega) hd)
  have hR₀ : R p i (p-k) = p^2 := by
    rw [hR, Nat.add_assoc _ (p-1) 1, Nat.sub_add_cancel hp.pos,
      Nat.add_right_comm, ← Nat.mul_add, Nat.add_sub_of_le hk',
      ← Nat.succ_mul, show (p-1).succ = p by omega, pow_two]
  have hlast : ¬ (p:ℤ)^(k+1) ∣ (B (p^(k+2)) (p^2) : ℤ) := by
    have hQ : p^2 < p^(k+2) := Nat.pow_lt_pow_right hp.one_lt (by omega)
    rw [B_dvd_iff hp (Nat.pow_pos hp.pos) hQ, padicValNat.prime_pow]
    omega
  have hc : ¬ (p:ℤ) ∣ (((p-1)*k).choose (p-k) : ℤ) :=
    mt Int.natCast_dvd_natCast.mp (low_unit hp hk hk')
  change ¬ (p:ℤ)^(k+1) ∣ ∑ j ∈ range (t p i+1), T j
  rw [← add_sum_erase _ T hindex, dvd_add_left htail]
  unfold T
  rw [hR₀, ht, mul_assoc, IsUnit.dvd_mul_left (isUnit_one.neg.pow _)]
  exact fun h => hlast ((Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left _ hc h)

#print axioms before
#print axioms endpoint

end GrossCrossings.Directional.LensDirect46.Low
