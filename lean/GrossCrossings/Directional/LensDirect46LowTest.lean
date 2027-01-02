import GrossCrossings.Directional.LensDirect46LowRow
import GrossCrossings.Directional.LensThreshold46
import GrossCrossings.Directional.LensSpecial46Range

/-! # Exact initial and full thresholds at A = k+2 for 1 ≤ k ≤ p -/

namespace GrossCrossings.Directional.LensDirect46.Low

open LensData46 LensSpecial46 LensOpt46

variable {p k d : ℕ}

theorem mul_gt (hp : p.Prime) : p-1 < p*(p-1) := by
  have h := Nat.mul_le_mul_right (p-1) hp.two_le
  have := hp.one_lt
  omega

theorem low_head (hp : p.Prime) (hk : 1 ≤ k) (hk' : k ≤ p)
    (hd : (p^2-1)*k+(p-1) ≤ d) : LensData46.head p (k+2) d := by
  let i := p*(p-1)*k+(p-1)
  have h₀ := hp.one_lt
  have h₁ := mul_gt hp
  have hi : i/p = (p-1)*k := by
    unfold i
    rw [Nat.mul_assoc p, Nat.mul_add_div hp.pos,
        Nat.div_eq_of_lt (by omega : p-1 < p), Nat.add_zero]
  have hi' : i/(p*(p-1)) = k := by
    unfold i
    rw [Nat.mul_add_div (by omega : 0 < p*(p-1)), Nat.div_eq_of_lt h₁, Nat.add_zero]
  rw [width hp] at hd
  refine ⟨i, by rw [hi]; unfold i; omega, ?_⟩
  rw [hi']
  exact endpoint hp hk hk' rfl

theorem low_full (hp : p.Prime) (hk : 1 ≤ k) (hk' : k ≤ p)
    (hh : LensData46.full p (k+2) d) : (p^2-1)*k+(p-1) ≤ d := by
  obtain ⟨i,hi,hn⟩ := hh
  by_contra! hd
  have hu : i+1 < p^3 := by have := bound hp hk'; omega
  have h₀ := hp.one_lt
  have h₁ := mul_gt hp
  let n := min (i/(p*(p-1))) ((d-i)/(p-1))
  change ¬ (p:ℤ)^(n+1) ∣ _ at hn
  apply hn
  by_cases hlt : n < k
  · exact C_dvd hp hu (by omega) (by omega)
  obtain ⟨ha,hb⟩ := le_min_iff.mp (show k ≤ n by omega)
  have hia := (Nat.le_div_iff_mul_le (show 0 < p*(p-1) by omega)).mp ha
  have hib := (Nat.le_div_iff_mul_le (show 0 < p-1 by omega)).mp hb
  rw [Nat.mul_comm k] at hia hib
  rw [width hp] at hd
  have hi' : i/(p*(p-1)) < k+1 := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < p*(p-1))).mpr
    rw [Nat.succ_mul, Nat.mul_comm k]
    omega
  rw [show n=k by unfold n; omega]
  exact before hp hk hk' (show i-p*(p-1)*k < p-1 by omega) (by omega)

private theorem digit (hp : p.Prime) {a : ℕ} (ha : a < p) (b : ℕ) :
    (p.digits (a+p*b)).sum = a + (p.digits b).sum := by
  by_cases h : a=0 ∧ b=0
  · simp [h.1,h.2]
  rw [Nat.digits_add p hp.one_lt a b ha (by omega), List.sum_cons]

theorem low_e (hp : p.Prime) (hk : 1 ≤ k) (hk' : k ≤ p) : e p k = 1 := by
  have he : (p-1)*k = p-k+p*(k-1) := by
    rw [Nat.sub_mul, Nat.mul_sub, Nat.one_mul, Nat.mul_one]
    have := Nat.mul_le_mul_left p hk
    rw [Nat.mul_one] at this
    omega
  have hs : (p.digits (k-1)).sum = k-1 := by
    simpa using digit hp (by omega : k-1 < p) 0
  have h := e_mul hp k
  rw [he,digit hp (by omega : p-k < p),hs] at h
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p-1 by have := hp.one_lt; omega)
  rw [Nat.mul_one]
  omega

theorem low_K (hp : p.Prime) (hk : 1 ≤ k) (hk' : k ≤ p) : K p (k+2) = k := by
  have he := low_e hp hk hk'
  have h₀ : K p (k+2) ≤ k := K_min (by omega)
  have h₁ := K_spec p (k+2)
  by_cases hz : K p (k+2) = 0
  · simp [hz,e] at h₁
  rw [low_e hp (by omega) (by omega)] at h₁
  omega

theorem low_cut (hp : p.Prime) (hk : 1 ≤ k) (hk' : k ≤ p) :
    cut p (k+2) = (p^2-1)*k+(p-1) := by
  unfold cut gamma
  rw [low_K hp hk hk',low_e hp hk hk',show k+2-(k+1)=1 by omega,Nat.mul_one]

theorem low (hp : p.Prime) (hk : 1 ≤ k) (hk' : k ≤ p) (d : ℕ) :
    (initial p (k+2) d ↔ cut p (k+2) ≤ d) ∧
    (LensData46.full p (k+2) d ↔ cut p (k+2) ≤ d) := by
  rw [low_cut hp hk hk',initial_iff_head hp.pos]
  have hl := low_full (d := d) hp hk hk'
  have hu := low_head (d := d) hp hk hk'
  exact ⟨⟨fun h => hl (LensThreshold46.head_full h),hu⟩,
    ⟨hl,fun h => LensThreshold46.head_full (hu h)⟩⟩

#print axioms low

end GrossCrossings.Directional.LensDirect46.Low
