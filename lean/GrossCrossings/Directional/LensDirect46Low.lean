import GrossCrossings.Directional.LensSpecial46Binomial
import Mathlib.Data.Nat.Choose.Lucas

/-! # The exceptional summands at exponents k+2, for 1 ≤ k ≤ p

Among indices with height k, a multiple of p² can occur early, but its
binomial multiplier then vanishes modulo p. At the endpoint the unique
such index is p², with a unit multiplier.
-/

namespace GrossCrossings.Directional.LensDirect46.Low

variable {p k j b : ℕ}

theorem low_digit (_hp : p.Prime) (hk : 1 ≤ k) (hk' : k ≤ p) :
    ((p-1)*k)%p = p-k := by
  have he : (p-1)*k = p-k+p*(k-1) := by
    rw [Nat.sub_mul, Nat.mul_sub, Nat.one_mul, Nat.mul_one]
    have := Nat.mul_le_mul_left p hk
    rw [Nat.mul_one] at this
    omega
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem low_unit (hp : p.Prime) (hk : 1 ≤ k) (hk' : k ≤ p) :
    ¬ p ∣ ((p-1)*k).choose (p-k) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := (p-1)*k) (k := p-k)
  rw [low_digit hp hk hk', Nat.mod_eq_of_lt (by omega : p-k < p),
    Nat.div_eq_of_lt (by omega : p-k < p), Nat.choose_self, Nat.choose_zero_right, mul_one] at h
  exact fun hd => hp.not_dvd_one ((h.dvd_iff dvd_rfl).mp hd)

theorem early_dvd (hp : p.Prime) (hk : 1 ≤ k) (hk' : k ≤ p)
    (hb : b < p-1) (hj : j ≤ (p-1)*k)
    (hd : p^2 ∣ (p-1)*k+b+1+(p-1)*j) :
    p ∣ ((p-1)*k).choose j := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨c,hc⟩ := hd
  have hc0 : 0 < c := by
    by_contra! hle
    rw [show c = 0 by omega, Nat.mul_zero] at hc
    omega
  have hck : c < k := by
    by_contra! hge
    have hm := Nat.mul_le_mul_left (p^2) hge
    rw [← hc] at hm
    have hj' := Nat.mul_le_mul_left (p-1) hj
    have hk₀ := Nat.mul_le_mul_left p hk
    rw [Nat.mul_one] at hk₀
    have he : (p-1)*k+(p-1)*((p-1)*k)+p*k = p^2*k := by
      rw [Nat.add_comm ((p-1)*k), ← Nat.succ_mul, show (p-1).succ = p by omega, ← Nat.mul_add,
        show (p-1)*k+k = p*k by rw [← Nat.succ_mul, show (p-1).succ = p by omega],
        pow_two, Nat.mul_assoc]
    omega
  have he : k+j = c*(p+1) ∧ b+1 = c := by
    have hrepr : (p-1)*(k+j)+(b+1) = (p-1)*(c*(p+1))+c := by
      have hmul : (p-1)*(p+1) = p^2-1 := by
        rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,pow_two]
        omega
      have hw := Nat.mul_le_mul_right c (show 1 ≤ p^2 by exact Nat.pow_pos hp.pos)
      rw [Nat.one_mul] at hw
      rw [Nat.mul_add, Nat.mul_left_comm (p-1) c, hmul, Nat.mul_comm c,
        Nat.sub_mul (p^2) 1 c, Nat.one_mul]
      omega
    have hu : ∀ x y, x < y → (p-1)*x+(p-1) ≤ (p-1)*y :=
      fun x y h => by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
    rcases lt_trichotomy (k+j) (c*(p+1)) with h|h|h
    · have := hu _ _ h
      omega
    · rw [h] at hrepr
      omega
    · have := hu _ _ h
      omega
  have hj' : j = p-k+c+p*(c-1) := by
    have hg := he.1
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm c] at hg
    rw [Nat.mul_sub,Nat.mul_one]
    have := Nat.le_mul_of_pos_right p hc0
    omega
  have hmod : j%p = p-k+c := by
    rw [hj', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := (p-1)*k) (k := j)
  rw [low_digit hp hk hk', hmod, Nat.choose_eq_zero_of_lt (by omega : p-k < p-k+c),
    Nat.zero_mul] at h
  exact Nat.modEq_zero_iff_dvd.mp h


theorem last_index (hp : p.Prime) (hk : 1 ≤ k) (hk' : k ≤ p)
    (hj : j ≤ (p-1)*k)
    (hd : p^2 ∣ (p-1)*k+p+(p-1)*j) : j = p-k := by
  have hv : p ∣ (p-1)*(k+j) := by
    rw [Nat.mul_add]
    apply (Nat.dvd_add_iff_left (dvd_refl p)).mpr
    rw [Nat.add_right_comm]
    exact (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
  have hp' := hp.one_lt
  have hn : ¬p ∣ p-1 := fun h => (Nat.le_of_dvd (by omega) h).not_gt (by omega)
  obtain ⟨a,ha⟩ := (hp.dvd_mul.mp hv).resolve_left hn
  have hb : a ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [← ha]
    have he : (p-1)*k + k = p*k := by rw [← Nat.succ_mul,show (p-1).succ = p by omega]
    omega
  have hc : p ∣ (p-1)*a+1 := by
    rw [show (p-1)*k+p+(p-1)*j = p*((p-1)*a+1) by
      rw [Nat.add_right_comm, ← Nat.mul_add, ha, Nat.mul_left_comm (p-1) p, Nat.mul_add p,
        Nat.mul_one]] at hd
    rw [pow_two] at hd
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos hd
  have hd' : p ∣ a-1 := by
    have hpa := Nat.le_mul_of_pos_left a hp.pos
    have h₁ : p ∣ p*a := dvd_mul_right _ _
    rw [Nat.sub_mul,Nat.one_mul] at hc
    have := Nat.dvd_sub h₁ hc
    rw [show p*a-(p*a-a+1) = a-1 by omega] at this
    exact this
  have ha1 : a = 1 := by
    by_cases hz : a = 0
    · rw [hz,Nat.mul_zero] at ha
      omega
    by_contra! hne
    have := Nat.le_of_dvd (by omega : 0 < a-1) hd'
    omega
  rw [ha1,Nat.mul_one] at ha
  omega

#print axioms early_dvd
#print axioms last_index

end GrossCrossings.Directional.LensDirect46.Low
