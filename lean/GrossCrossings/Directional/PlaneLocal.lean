import GrossCrossings.Directional.IsometricCounts

/-!
# Producing a common plane from one auxiliary modulus

A root of -24p modulo a suitable leading coefficient gives an explicit
reduced plane. There are infinitely many such primes in every reduced
progression. This is a sufficient condition at a single prime and does
not assert eventual supply at every prime.
-/

open Filter
namespace GrossCrossings.Directional

/-- Center the root before forming the last coefficient. No primality
or squarefreeness assumption is imposed on the auxiliary modulus. -/
theorem planeSupply_of_square {p D : ℕ} (hd : 192 ≤ D) (hm : D % 24 = 23)
    (hs : D^2 ≤ 24*p) {r : ℤ} (hroot : (D : ℤ) ∣ r^2 + 24*(p : ℤ)) :
    PlaneSupply p := by
  have hpos : 0 < (D : ℤ) := by omega
  obtain ⟨z,hlo,hhi⟩ := axis_center hpos r
  let b : ℤ := D*z+r
  have hb : 2*|b| ≤ (D : ℤ) := by
    dsimp only [b]
    rcases le_or_gt 0 ((D : ℤ)*z+r) with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg h]
      omega
  have hdiv : (D : ℤ) ∣ b^2 + 24*(p : ℤ) := by
    obtain ⟨c,hc⟩ := hroot
    refine ⟨(D : ℤ)*z^2+2*z*r+c, ?_⟩
    dsimp only [b]
    linarith only [hc]
  obtain ⟨c,hc⟩ := hdiv
  have h : (D : ℤ)^2 ≤ 24*(p : ℤ) := by exact_mod_cast hs
  refine ⟨D,b,c,hb,?_,by omega,by linarith only [hc],1,0,?_⟩
  · apply le_of_mul_le_mul_left _ hpos
    linarith only [h,hc,sq_nonneg b]
  · simp only [binaryNorm,one_pow,zero_pow (by decide : 2 ≠ 0),mul_one,mul_zero,add_zero]
    omega

/-- The convenient Legendre-symbol test. Doubling a square root of
-6p gives a square root of -24p. -/
theorem planeSupply_of_legendre {p D : ℕ} [Fact D.Prime]
    (hd : 192 ≤ D) (hm : D % 24 = 23) (hs : D^2 ≤ 24*p)
    (hleg : legendreSym D (-6*(p : ℤ)) = 1) : PlaneSupply p := by
  have hn : ((-6*(p:ℤ) : ℤ) : ZMod D) ≠ 0 := by
    intro hz
    have h := (legendreSym.eq_zero_iff D _).mpr hz
    omega
  obtain ⟨t,ht⟩ := (legendreSym.eq_one_iff D hn).mp hleg
  apply planeSupply_of_square hd hm hs (r:=2*(t.val:ℤ))
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ D).mp
  push_cast
  rw [ZMod.natCast_zmod_val]
  push_cast at ht
  calc
    _ = -4 * (-6*(p : ZMod D) - t*t) := by ring
    _ = 0 := by rw [ht, sub_self, mul_zero]

/-- The residue -6 permits the fixed integral root 12. -/
theorem planeSupply_of_residue {p D : ℕ} (hd : 192 ≤ D) (hm : D % 24 = 23)
    (hs : D^2 ≤ 24*p) (hr : (p+6) % D = 0) : PlaneSupply p := by
  have h : (D : ℤ) ∣ (p : ℤ)+6 := by exact_mod_cast Nat.dvd_of_mod_eq_zero hr
  apply planeSupply_of_square hd hm hs (r:=12)
  rw [show (12:ℤ)^2 + 24*p = 24*((p:ℤ)+6) by ring]
  exact dvd_mul_of_dvd_right h _

theorem planeSupply_of_sieve {p D : ℕ} (ha : AxisPrime D)
    (hs : D^2 ≤ 24*p) (hr : SieveClass D p) : PlaneSupply p :=
  planeSupply_of_residue (by have := ha.2.1; omega) ha.2.2 hs hr.2.1

/-- At a prime, every covering threshold satisfies the one-sixth bound
whenever a single auxiliary Legendre test succeeds. -/
theorem one_sixth_of_legendre {p D B : ℕ} [Fact D.Prime] (hp : p.Prime)
    (hd : 192 ≤ D) (hm : D % 24 = 23) (hs : D^2 ≤ 24*p)
    (hleg : legendreSym D (-6*(p : ℤ)) = 1) (hB : WeakCovers p B) :
    p ≤ 6*B :=
  via_plane hp (planeSupply_of_legendre hd hm hs hleg) (hB.covers hp.pos)

/-- A concrete progression with no character computation. -/
theorem one_sixth_239 {p B : ℕ} (hp : p.Prime) (hsize : 2381 ≤ p)
    (hres : p % 239 = 233) (hB : WeakCovers p B) : p ≤ 6*B := by
  have hs : 239^2 ≤ 24*p := by omega
  have hr : (p+6)%239 = 0 := by omega
  exact via_plane hp (planeSupply_of_residue (by decide) (by decide) hs hr) (hB.covers hp.pos)

/-- Each reduced progression contains a further reduced progression
on which one fixed auxiliary modulus works for all large primes. -/
theorem planeSupply_subprogression {m a : ℕ} (hm : m ≠ 0) (ha : a.Coprime m) :
    ∃ D r : ℕ, AxisPrime D ∧ m < D ∧ r.Coprime (D*m) ∧
      ∀ p : ℕ, p ≡ r [MOD D*m] → p ≡ a [MOD m] ∧
        (D^2 ≤ 24*p → PlaneSupply p) := by
  obtain ⟨D,hD,haxis⟩ := frequently_atTop.mp axis_frequently (m+1)
  have hprime := haxis.1
  have hlarge := haxis.2.1
  have hcop : D.Coprime m := Nat.coprime_of_lt_prime hm (by omega) hprime
  obtain ⟨r,hr,hr'⟩ := Nat.chineseRemainder hcop (D-6) a
  have hd : r.Coprime D := by
    rw [Nat.coprime_iff_gcd_eq_one,hr.gcd_eq]
    exact (Nat.coprime_of_lt_prime (by omega : D-6 ≠ 0) (by omega) hprime).symm
  have hc : r.Coprime m := by
    rw [Nat.coprime_iff_gcd_eq_one,hr'.gcd_eq]
    exact ha
  refine ⟨D,r,haxis,by omega,hd.mul_right hc,?_⟩
  intro p hp
  refine ⟨(hp.of_dvd (dvd_mul_left m D)).trans hr',?_⟩
  intro hs
  have h := ((hp.of_dvd (dvd_mul_right D m)).trans hr).add_right 6
  rw [Nat.sub_add_cancel (by omega : 6 ≤ D)] at h
  exact planeSupply_of_residue (by omega) haxis.2.2 hs
    (h.trans (show D ≡ 0 [MOD D] by simp [Nat.ModEq]))

/-- A statement over all primes in any chosen reduced residue class
with the coverage implication internal to the set. -/
theorem planeSupply_infinite_progression {m a : ℕ} (hm : m ≠ 0) (ha : a.Coprime m) :
    Set.Infinite {p : ℕ | p.Prime ∧ p ≡ a [MOD m] ∧ PlaneSupply p ∧
      ∀ B : ℕ, WeakCovers p B → p ≤ 6*B} := by
  obtain ⟨D,r,hd,_,hcop,h⟩ := planeSupply_subprogression hm ha
  apply Nat.frequently_atTop_iff_infinite.mp
  rw [frequently_atTop]
  intro n
  obtain ⟨p,hp,hprime,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (max n (D^2)) (Nat.mul_ne_zero hd.1.ne_zero hm) hcop
  obtain ⟨hpmod,hplane⟩ := h p hmod
  have hs := hplane (by omega)
  exact ⟨p,by omega,hprime,hpmod,hs,fun _ hB => via_plane hprime hs (hB.covers hprime.pos)⟩

end GrossCrossings.Directional
