import GrossCrossings.Directional.PartnerSieve
import GrossCrossings.Directional.PartnerScaleUnitRows

/-!
# Primitive coprime blocks on a fixed diagonal

For a fixed pair of diagonal entries, discard at most two congruence
classes of the off-diagonal entry at the odd primes dividing aD.
The first diagonal entry alone suffices to enforce primitivity.
-/

open Finset

namespace GrossCrossings.Directional.PartnerSieve
open BlockUnit

noncomputable section

def primes (N : ℕ) := N.primeFactors.erase 2

def row (a b : ℤ) (D : ℕ) (l r : ℝ) : Finset ℤ :=
  (progression l r 2 1).filter fun u =>
    (a.natAbs.gcd b.natAbs).Coprime u.natAbs ∧ D.Coprime (a*b-u^2).natAbs

variable {a b x : ℤ} {D p N : ℕ} {l r : ℝ}

theorem odd_prime {p : ℕ} (hp : p ∈ primes N) : p.Prime ∧ p % 2 = 1 := by
  obtain ⟨hn,hm⟩ := mem_erase.mp hp
  have h := Nat.prime_of_mem_primeFactors hm
  exact ⟨h, Nat.odd_iff.mp (h.odd_of_ne_two hn)⟩

/-- Distinct odd primes allow a telescoping lower bound with one power
of their number, rather than two. -/
theorem density_lower (a b : ℤ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p % 2 = 1) :
    1 / (2*(s.card : ℝ) + 1) ≤ density a b s := by
  induction s using Finset.induction_on_max with
  | empty => simp [density]
  | insert p s hmax ih =>
    have hn : p ∉ s := fun h => (hmax p h).false
    have hp := hs p (mem_insert_self ..)
    have hu : ∀ q ∈ s, q.Prime ∧ q % 2 = 1 := fun q hq => hs q (mem_insert_of_mem hq)
    have hc : s.card ≤ p/2-1 := by
      have hi : s.card ≤ (Ico 1 (p/2)).card := by
        apply card_le_card_of_injOn (fun q => q/2)
        · intro q hq
          have ht := (hu q hq).1.two_le
          have hq' := (hu q hq).2
          have hlt := hmax q hq
          apply mem_Ico.mpr
          change 1 ≤ q / 2 ∧ q / 2 < p / 2
          omega
        · intro q hq t ht he
          have h1 := (hu q hq).2
          have h2 := (hu t ht).2
          dsimp at he
          omega
      simpa using hi
    have hpp := hp.1.two_le
    have ht : 2*(s.card : ℝ)+3 ≤ p := by
      exact_mod_cast (show 2*s.card+3 ≤ p by omega)
    have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
    have hf : (2*(s.card : ℝ)+1)/(2*(s.card : ℝ)+3) ≤
        1 - (#(roots a b p) : ℝ)/p := by
      have h1 : (#(roots a b p) : ℝ) ≤ 2 := by exact_mod_cast roots_bound a b hp.1
      calc
        _ = 1 - 2/(2*(s.card : ℝ)+3) := by field_simp; ring
        _ ≤ _ := sub_le_sub_left ((div_le_div_of_nonneg_right h1 hp₀.le).trans
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) ht)) _
    rw [card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one, density, prod_insert hn]
    calc
      _ = (2*(s.card : ℝ)+1)/(2*(s.card : ℝ)+3) * (1/(2*(s.card : ℝ)+1)) := by
        field_simp
        ring
      _ ≤ _ := mul_le_mul hf (ih hu) (by positivity) ((by positivity :
        (0 : ℝ) ≤ (2*(s.card : ℝ)+1)/(2*(s.card : ℝ)+3)).trans hf)

private theorem of_int_dvd {u : ℤ} (h : p ∣ u.natAbs) : (p : ℤ) ∣ u :=
  Int.dvd_natAbs.mp (by exact_mod_cast h)

theorem sift_sub (ha : a ≠ 0) (hD : D ≠ 0) (hodd : ¬2 ∣ D) :
    sift a b l r (primes (a.natAbs*D)) 2 1 ⊆ row a b D l r := by
  intro u hu
  obtain ⟨hv,hm⟩ := mem_filter.mp hu
  have hn : a.natAbs*D ≠ 0 := mul_ne_zero (Int.natAbs_ne_zero.mpr ha) hD
  have hu₂ : ¬ 2 ∣ u.natAbs := by
    intro he
    have he' : (2 : ℤ) ∣ u := of_int_dvd he
    have hz : u ≡ 1 [ZMOD 2] := (mem_progression.mp hv).2
    exact (by norm_num : ¬ (2:ℤ) ∣ 1) (hz.dvd_iff.mp he')
  refine mem_filter.mpr ⟨hv,?_,?_⟩
  · by_contra h
    obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd h
    have hpa := hg.trans ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..))
    have hpu := hg.trans (Nat.gcd_dvd_right ..)
    have hp₂ : p ≠ 2 := fun e => hu₂ (e ▸ hpu)
    have hpm : p ∈ primes (a.natAbs*D) :=
      mem_erase.mpr ⟨hp₂,Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_of_dvd_left hpa _,hn⟩⟩
    exact hm p hpm (dvd_sub (dvd_mul_of_dvd_left (of_int_dvd hpa) _)
      (dvd_pow (of_int_dvd hpu) (by decide : (2 : ℕ) ≠ 0)))
  · by_contra h
    obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd h
    have hpd := hg.trans (Nat.gcd_dvd_left ..)
    have hp₂ : p ≠ 2 := fun e => hodd (e ▸ hpd)
    have hpm : p ∈ primes (a.natAbs*D) :=
      mem_erase.mpr ⟨hp₂,Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_of_dvd_right hpd _,hn⟩⟩
    exact hm p hpm (of_int_dvd (hg.trans (Nat.gcd_dvd_right ..)))

/-- A concrete lower bound for every positive odd D. -/
theorem row_lower (b : ℤ) (ha : a ≠ 0) (hD : D ≠ 0) (hodd : ¬2 ∣ D)
    (hlr : l ≤ r) :
    (r-l)/2 / (2*((primes (a.natAbs*D)).card : ℝ)+1)
      - 3^(primes (a.natAbs*D)).card ≤ (#(row a b D l r) : ℝ) := by
  let s := primes (a.natAbs*D)
  have h : ∀ p ∈ s, p.Prime ∧ p % 2 = 1 := fun _ hp => odd_prime hp
  have hc : ∀ p ∈ s, Nat.Coprime 2 p :=
    fun p hp => (Nat.coprime_primes Nat.prime_two (h p hp).1).mpr
      (fun e => (mem_erase.mp hp).1 e.symm)
  have hb := (abs_le.mp (count_error a b hlr (fun p hp => (h p hp).1)
    (by decide : 0 < (2:ℕ)) hc 1)).1
  have h₀ := mul_le_mul_of_nonneg_left (density_lower a b s h)
    (div_nonneg (sub_nonneg.mpr hlr) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_one_div] at h₀
  have h₁ : (#(sift a b l r s 2 1) : ℝ) ≤ #(row a b D l r) :=
    Nat.cast_le.mpr (card_le_card (sift_sub ha hD hodd))
  norm_num at hb
  change (r-l)/2 / (2*(s.card : ℝ)+1) - 3^s.card ≤ _
  linarith only [hb,h₀,h₁]

end
end GrossCrossings.Directional.PartnerSieve
