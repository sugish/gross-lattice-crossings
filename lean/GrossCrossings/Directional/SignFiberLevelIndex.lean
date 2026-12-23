import GrossCrossings.Directional.SignFiberLevel
import Mathlib.GroupTheory.Index
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Positivity

/-!
# Principal index and level cost

The level calculation in `poisson-level.md`, §3, uses the full general
linear group. Reduction into matrices over a finite ring of size Q gives
an index at most Q⁴ even if the reduction on units is not surjective.
The calculation below concerns the finite-prime part of that cost.
-/

namespace GrossCrossings.Directional.SignFiberLevelIndex

open GrossCrossings.Directional.SignFiberLevel

section Reduction

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Identify the kernel by the scalar congruence of the ring homomorphism. -/
theorem kernel_level (f : R →+* S) (q : R) (hf : ∀ x, f x = 0 ↔ q ∣ x)
    (u : (Mat R)ˣ) : u ∈ (ambient f).ker ↔ AtLevel q u := by
  rw [MonoidHom.mem_ker, Units.ext_iff]
  change f.mapMatrix (u : Mat R) = 1 ↔ _
  rw [← sub_eq_zero, ← map_one f.mapMatrix, ← map_sub, ← Matrix.ext_iff]
  exact forall_congr' fun i => forall_congr' fun j => hf _

theorem index_bound [Finite S] (f : R →+* S) :
    0 < (ambient f).ker.index ∧ (ambient f).ker.index ≤ (Nat.card S)^4 := by
  rw [Subgroup.index_ker]
  let e : (ambient f).range → Fin 2 → Fin 2 → S := fun u => (u.val : Mat S)
  have he : Function.Injective e := fun _ _ h => Subtype.ext (Units.ext h)
  let _ : Finite (ambient f).range := Finite.of_injective e he
  refine ⟨Nat.card_pos, ?_⟩
  have h := Nat.card_le_card_of_injective _ he
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, ← pow_mul] at h
  exact h

end Reduction

section FinitePlaces

/-- The local prime-power level has the same divisibility condition as Q. -/
theorem local_level {p : ℕ} [hp : Fact p.Prime] (Q : ℕ) (hQ : Q ≠ 0) (x : ℤ_[p]) :
    PadicInt.toZModPow (Q.factorization p) x = 0 ↔ (Q : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  have h : ¬ p ∣ Q / p ^ Q.factorization p := by
    intro hp'
    have hdiv := Nat.mul_dvd_mul_left (p ^ Q.factorization p) hp'
    rw [Nat.ordProj_mul_ordCompl_eq_self, ← pow_succ,
      hp.out.pow_dvd_iff_le_factorization hQ] at hdiv
    exact (Nat.not_succ_le_self _) hdiv
  have hu : IsUnit ((Q / p ^ Q.factorization p : ℕ) : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    exact le_antisymm (PadicInt.norm_le_one _)
      (le_of_not_gt (fun ht => h (PadicInt.norm_natCast_lt_one_iff.mp ht)))
  have he : (Q : ℤ_[p]) =
      (p : ℤ_[p]) ^ Q.factorization p * ((Q / p ^ Q.factorization p : ℕ) : ℤ_[p]) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self]
  rw [he]
  constructor
  · intro hx
    refine dvd_trans ?_ hx
    simpa only [mul_one] using
      mul_dvd_mul_left ((p : ℤ_[p]) ^ Q.factorization p) (hu.dvd (a := 1))
  · exact fun hx => dvd_trans (dvd_mul_right _ _) hx

/-- The profinite integer ring, represented as the product of the local rings. -/
abbrev Local (p : Nat.Primes) := @PadicInt p.val ⟨p.property⟩

abbrev Integral := ∀ p : Nat.Primes, Local p

abbrev Residue (Q : ℕ) := ∀ p : ↥Q.primeFactors, ZMod (p.val ^ Q.factorization p.val)

theorem residue_size (Q : ℕ) (hQ : Q ≠ 0) : Nat.card (Residue Q) = Q := by
  rw [Nat.card_pi]
  simp only [Nat.card_zmod]
  exact (Finset.prod_attach Q.primeFactors (fun p => p ^ Q.factorization p)).trans
    (Nat.prod_primeFactors_pow_factorization hQ).symm

noncomputable def reduce (Q : ℕ) : Integral →+* Residue Q :=
  RingHom.pi fun p =>
    let r : Nat.Primes := ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩
    let _ : Fact p.val.Prime := ⟨r.property⟩
    (PadicInt.toZModPow (p := p.val) (Q.factorization p.val)).comp (Pi.evalRingHom Local r)

/-- Away from the finitely many primes dividing Q the level is a unit. -/
theorem reduce_zero (Q : ℕ) (hQ : Q ≠ 0) (x : Integral) :
    reduce Q x = 0 ↔ (Q : Integral) ∣ x := by
  constructor
  · intro h
    have hall : ∀ p : Nat.Primes, (Q : Local p) ∣ x p := by
      intro p
      let _ : Fact p.val.Prime := ⟨p.property⟩
      by_cases hd : p.val ∣ Q
      · let j : ↥Q.primeFactors := ⟨p.val, Nat.mem_primeFactors.mpr ⟨p.property, hd, hQ⟩⟩
        exact (local_level (p := p.val) Q hQ (x p)).mp (congrFun h j)
      · have hu : IsUnit (Q : ℤ_[p.val]) := by
          rw [PadicInt.isUnit_iff]
          exact le_antisymm (PadicInt.norm_le_one _)
            (le_of_not_gt (fun ht => hd (PadicInt.norm_natCast_lt_one_iff.mp ht)))
        exact hu.dvd
    choose w hw using hall
    exact ⟨w, funext hw⟩
  · rintro ⟨a, rfl⟩
    funext j
    let p : Nat.Primes := ⟨j.val, Nat.prime_of_mem_primeFactors j.property⟩
    let _ : Fact p.val.Prime := ⟨p.property⟩
    exact (local_level (p := p.val) Q hQ ((Q : Local p) * a p)).mpr (dvd_mul_right _ _)

noncomputable def principal (Q : ℕ) : Subgroup (Mat Integral)ˣ := (ambient (reduce Q)).ker

theorem principal_mem (Q : ℕ) (hQ : Q ≠ 0) (u : (Mat Integral)ˣ) :
    u ∈ principal Q ↔ AtLevel (Q : Integral) u :=
  kernel_level _ _ (reduce_zero Q hQ) _

theorem principal_index (Q : ℕ) (hQ : Q ≠ 0) :
    0 < (principal Q).index ∧ (principal Q).index ≤ Q^4 := by
  let _ : ∀ p : ↥Q.primeFactors, Finite (ZMod (p.val ^ Q.factorization p.val)) :=
    fun p =>
      let _ : NeZero p.val := ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
      inferInstance
  have h := index_bound (reduce Q)
  rw [residue_size Q hQ] at h
  exact h

/-- The same upper bound holds for a larger stabilizer. -/
theorem stabilizer_index (Q : ℕ) (hQ : Q ≠ 0) (H : Subgroup (Mat Integral)ˣ)
    (hH : principal Q ≤ H) : 0 < H.index ∧ H.index ≤ Q^4 := by
  obtain ⟨hpos, hle⟩ := principal_index Q hQ
  let _ : (principal Q).FiniteIndex := Subgroup.finiteIndex_iff.mpr hpos.ne'
  refine ⟨Nat.pos_of_ne_zero ?_, (Subgroup.index_antitone hH).trans hle⟩
  exact Subgroup.finiteIndex_iff.mp (Subgroup.finiteIndex_of_le hH)

end FinitePlaces

section Exponents

theorem rpow_cost (I k j : ℕ) (h : I ≤ 8^4*k^j) {β : ℝ} (hβ : 0 ≤ β) :
    (I : ℝ)^β ≤ (8 : ℝ)^(4*β) * (k : ℝ)^((j : ℝ)*β) := by
  have hh : (I : ℝ) ≤ (8 : ℝ)^4 * (k : ℝ)^j := by exact_mod_cast h
  have h8 : ((8 : ℝ)^4)^β = (8 : ℝ)^(4*β) := by
    simpa using (Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 8) 4 β).symm
  calc
    _ ≤ ((8 : ℝ)^4 * (k : ℝ)^j)^β := Real.rpow_le_rpow (by positivity) hh hβ
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity), h8,
        Real.rpow_natCast_mul (Nat.cast_nonneg k) j]

/-- The conductor contribution s costs at most two further powers of k. -/
theorem general_cost {k s : ℕ} (hk : 0 < k) (hs : s^2 ∣ k) {β : ℝ} (hβ : 0 ≤ β)
    (H : Subgroup (Mat Integral)ˣ) (hH : principal (8*k*s) ≤ H) :
    (H.index : ℝ)^β ≤ (8 : ℝ)^(4*β) * (k : ℝ)^(6*β) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp [hk.ne'] at hs
  have hi := (stabilizer_index (8*k*s) (by positivity) H hH).2
  have h : H.index ≤ 8^4 * k^6 := by
    calc
      _ ≤ (8*k*s)^4 := hi
      _ = 8^4*k^4*(s^2)^2 := by ring
      _ ≤ 8^4*k^4*k^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd hk hs) _)
      _ = _ := by ring
  simpa using rpow_cost H.index k 6 h hβ

/-- For squarefree k every admissible s is one. -/
theorem squarefree_cost {k s : ℕ} (hk : 0 < k) (hs : s^2 ∣ k) (hsq : Squarefree k)
    {β : ℝ} (hβ : 0 ≤ β) (H : Subgroup (Mat Integral)ˣ) (hH : principal (8*k*s) ≤ H) :
    (H.index : ℝ)^β ≤ (8 : ℝ)^(4*β) * (k : ℝ)^(4*β) := by
  have h1 : s = 1 := Nat.isUnit_iff.mp (hsq s (by simpa [sq] using hs))
  rw [h1, mul_one] at hH
  have hi := (stabilizer_index (8*k) (by positivity) H hH).2
  rw [mul_pow] at hi
  simpa using rpow_cost H.index k 4 hi hβ

end Exponents

section TranslatedTest

variable {S X Y : Type*} [CommRing S]

/-- Stabilizer for the induced right action of the integral group. -/
def stabilizer (f : Integral →+* S) (act : X → (Mat S)ˣ → X)
    (h1 : ∀ x, act x 1 = x) (hact : ∀ x a b, act (act x a) b = act x (a * b))
    (Ψ : X → Y) : Subgroup (Mat Integral)ˣ where
  carrier := {u | ∀ x, Ψ (act x (ambient f u)) = Ψ x}
  one_mem' := by
    intro x
    rw [map_one, h1]
  mul_mem' := by
    intro u v hu hv x
    rw [map_mul, ← hact, hv _, hu _]
  inv_mem' := by
    intro u hu x
    have h := hu (act x (ambient f u⁻¹))
    rw [hact, ← map_mul, inv_mul_cancel, map_one, h1] at h
    exact h.symm

/-- The finite group cost of translating a test from either Gross content.
The exponents concern the index factor alone. Analytic estimates on
derivatives and torus periods remain separate inputs. -/
theorem translated_cost {k s : ℕ} (hk : 0 < k) (hs : s^2 ∣ k) {β : ℝ} (hβ : 0 ≤ β)
    (f : Integral →+* S) (four : Bool)
    (g : (Mat S)ˣ) (c : S) (hg : (g : Mat S) = c • f.mapMatrix (frame four (s : Integral)))
    (act : X → (Mat S)ˣ → X) (h1 : ∀ x, act x 1 = x)
    (hact : ∀ x a b, act (act x a) b = act x (a * b))
    (Φ : X → Y) (hΦ : ∀ x v, AtLevel (4*(k : Integral)) v → Φ (act x (ambient f v)) = Φ x) :
    let H := stabilizer f act h1 hact (fun x => Φ (act x g))
    0 < H.index ∧ H.index ≤ (8*k*s)^4 ∧
      (H.index : ℝ)^β ≤ (8 : ℝ)^(4*β) * (k : ℝ)^(6*β) ∧
      (Squarefree k → (H.index : ℝ)^β ≤ (8 : ℝ)^(4*β) * (k : ℝ)^(4*β)) := by
  let H := stabilizer f act h1 hact (fun x => Φ (act x g))
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp [hk.ne'] at hs
  have hq : 8*k*s ≠ 0 := by positivity
  have hH : principal (8*k*s) ≤ H := by
    intro u hu x
    apply right_level f four s k g c hg act hact Φ hΦ x u
    simpa using (principal_mem (8*k*s) hq u).mp hu
  obtain ⟨hpos, hle⟩ := stabilizer_index _ hq H hH
  exact ⟨hpos, hle, general_cost hk hs hβ H hH, fun h => squarefree_cost hk hs h hβ H hH⟩

end TranslatedTest

end GrossCrossings.Directional.SignFiberLevelIndex
