import GrossCrossings.Directional.BlockUnitSlice

/-!
# From a prime determinant to the unit test for the binary block

The primitive-block assertion uses the mixed entry u to exclude a
common prime divisor. The resulting CRT vector works for all possible
last columns of the same block.
-/

namespace GrossCrossings.Directional.BlockUnit

open GrossCrossings.Directional.ReturnArithmetic

variable {D p : ℕ} {a b u x y l : ℤ}

theorem primitive_of_completion (hp : p.Prime) (hu : u % 2 = 1) (hsmall : u.natAbs < p)
    (hdet : det3 a b u x y l = 2 * (p:ℤ)) : Primitive a b u := by
  by_contra hn
  unfold Primitive at hn
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hn
  have hqab := hqd.trans (Nat.gcd_dvd_left ..)
  have hqu := hqd.trans (Nat.gcd_dvd_right ..)
  have hd {z : ℤ} (hz : q ∣ z.natAbs) : (q:ℤ) ∣ z :=
    Int.natAbs_dvd_natAbs.mp (by simpa using hz)
  have ha := hd (hqab.trans (Nat.gcd_dvd_left ..))
  have hb := hd (hqab.trans (Nat.gcd_dvd_right ..))
  have hqu' := hd hqu
  have hf : (q:ℤ) ∣ form a b u x y :=
    dvd_add (dvd_sub (dvd_mul_of_dvd_left hb _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqu' _) _) _))
      (dvd_mul_of_dvd_left ha _)
  have hm : (q:ℤ) ∣ minor a b u :=
    dvd_sub (dvd_mul_of_dvd_left ha _) (dvd_pow hqu' (by decide : 2 ≠ 0))
  have hdet' : (q:ℤ) ∣ 2 * (p:ℤ) := by
    rw [← hdet, expansion]
    exact dvd_sub (dvd_mul_of_dvd_left hm _) hf
  have h2p : q ∣ 2 * p := by exact_mod_cast hdet'
  rcases hq.dvd_mul.mp h2p with h2|hqp
  · have he := ((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hq.ne_one
    subst q
    norm_num at hqu'
    omega
  have he := ((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one
  subst q
  have hpos : 0 < u.natAbs := by omega
  exact (Nat.not_dvd_of_pos_of_lt hpos hsmall) hqu

theorem odd_minor (hD : (D:ℤ) = minor a b u) (ha : 2 ∣ a) (hu : u % 2 = 1) :
    Odd D := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨u', rfl⟩ : ∃ k : ℤ, u = 2*k + 1 := ⟨u / 2, by omega⟩
  have he : (D:ℤ) = 2*(a'*b-2*u'^2-2*u'-1) + 1 := by rw [hD, minor]; ring
  exact ⟨D / 2, by omega⟩

theorem completed_unit (hp : p.Prime) (hD : (D:ℤ) = minor a b u) (hd : D < p)
    (ha : 2 ∣ a) (hu : u % 2 = 1) (hdet : det3 a b u x y l = 2 * (p:ℤ)) :
    IsCoprime (D:ℤ) (form a b u x y) := by
  obtain ⟨k,hk⟩ := odd_minor hD ha hu
  have hpos : D ≠ 0 := by omega
  apply coprime_of_avoid hpos
  intro q hq hf
  obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hq
  have hm : (q:ℤ) ∣ minor a b u := by rw [← hD]; exact_mod_cast hdiv
  have hdet' : (q:ℤ) ∣ 2 * (p:ℤ) := by
    rw [← hdet, expansion]
    exact dvd_sub (dvd_mul_of_dvd_left hm _) hf
  have h2p : q ∣ 2 * p := by exact_mod_cast hdet'
  rcases hprime.dvd_mul.mp h2p with h2|hqp
  · have he := ((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hprime.ne_one
    subst q
    omega
  have he := ((Nat.dvd_prime hp).mp hqp).resolve_left hprime.ne_one
  subst q
  exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hpos) hd) hdiv

/-- The same witness gives every divisor test and the even completion test. -/
theorem primitive_reduction (hc : Primitive a b u) (hD : (D:ℤ) = minor a b u)
    (ha : 2 ∣ a) (hb : 2 ∣ b) (hu : u % 2 = 1) :
    ∃ i j : ℤ, IsCoprime (D:ℤ) (form a b u i j) ∧
      (∀ d : ℤ, d ∣ (D:ℤ) → LinearTest a b u i j d) ∧
      ∀ X Y n : ℤ, (∃ L : ℤ, 2 ∣ L ∧ det3 a b u X Y L = 2*n) ↔
        (D:ℤ) ∣ 2*n*form a b u i j + pairing a b u i j X Y ^ 2 := by
  obtain ⟨i, j, h⟩ := exists_unit hc (odd_minor hD ha hu)
  refine ⟨i, j, h, ?_⟩
  rw [hD] at h ⊢
  exact ⟨fun _ hd => linear_test hd h, fun _ _ _ => completion_iff ha hb hu h⟩

/-- The actual prime determinant provides the hypotheses and a unit value
of the resulting linear coordinate at the observed column. -/
theorem prime_reduction (hp : p.Prime) (hD : (D:ℤ) = minor a b u) (hd : D < p)
    (ha : 2 ∣ a) (hb : 2 ∣ b) (hu : u % 2 = 1) (hsmall : u.natAbs < p)
    (hdet : det3 a b u x y l = 2 * (p:ℤ)) :
    ∃ i j : ℤ, IsCoprime (D:ℤ) (form a b u i j) ∧
      (∀ d : ℤ, d ∣ (D:ℤ) → LinearTest a b u i j d) ∧
      IsCoprime (D:ℤ) (pairing a b u i j x y) := by
  have hc := primitive_of_completion hp hu hsmall hdet
  obtain ⟨i, j, h, hs, _⟩ := primitive_reduction hc hD ha hb hu
  exact ⟨i, j, h, hs, ((hs D (dvd_refl _)).2 x y).mp (completed_unit hp hD hd ha hu hdet)⟩

end GrossCrossings.Directional.BlockUnit
