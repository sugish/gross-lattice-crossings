import GrossCrossings.Directional.SharpResidue

/-!
# Legendre criterion and the eleven corrections

The local table uses the square predicate in ZMod 23. Its two finite
quantifiers range over all 23 possible residues and all 11 centered
positive roots. The global infinitude in each row uses Dirichlet.
-/
open Filter
namespace GrossCrossings.Directional

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem nonsquare_table_23 : ∀ x : ZMod 23,
    (¬∃ z : ZMod 23, x = z * z) ↔
      ∃ i : Fin 11, 23 ∣ 8*(x.val:ℤ) + ((i.val:ℤ)+1)^2 := by
  decide +kernel

/-- The root needed for the two explicit matrices exists precisely on
the nonsquare residue classes. This also handles multiples of 23. -/
theorem centered_root_23_iff [Fact (Nat.Prime 23)] (p : ℕ) :
    (∃ t : ℤ, 1 ≤ t ∧ t ≤ 11 ∧ 23 ∣ 8*(p:ℤ)+t^2) ↔
    legendreSym 23 (p:ℤ) = -1 := by
  rw [legendreSym.eq_neg_one_iff' 23]
  change _ ↔ ¬∃ z : ZMod 23, (p:ZMod 23) = z * z
  rw [nonsquare_table_23,ZMod.val_natCast]
  constructor
  · rintro ⟨t,ht,ht',hd⟩
    let i : Fin 11 := ⟨(t-1).toNat,by omega⟩
    refine ⟨i,?_⟩
    have hi : (i.val:ℤ)+1 = t := by dsimp only [i]; omega
    rw [hi]
    omega
  · rintro ⟨i,hi⟩
    exact ⟨(i.val:ℤ)+1,by omega,by omega,by omega⟩

/-- The criterion needs only the upper alternative and coverage by H.
Coverage alone supplies the lower bound from each centered root. -/
theorem sharp_legendre {p H : ℕ} [Fact (Nat.Prime 23)] (hp : p.Prime)
    (hbig : 138240 ≤ p) (covers : Covers p H)
    (law : 23*H < 8*p ∨ ∃ t : ℤ, 1 ≤ t ∧ t ≤ 11 ∧ 23*(H:ℤ) = 8*(p:ℤ)+t^2) :
    8*p ≤ 23*H ↔ legendreSym 23 (p:ℤ) = -1 := by
  rw [← centered_root_23_iff]
  constructor
  · intro h
    obtain ⟨t,ht,ht',he⟩ := law.resolve_left (not_lt.mpr h)
    exact ⟨t,ht,ht',H,he.symm⟩
  · rintro ⟨t,ht,ht',hroot⟩
    have := via_twenty_three_root hp (by omega) ⟨ht,ht'⟩ hroot covers
    have hsq := sq_nonneg t
    omega

/-- Since 8 times 20 is −1 modulo 23, the class for correction t²
is 20 t² modulo 23. -/
def correctionClass (t : ℕ) : ℕ := 20*t^2 % 23

private theorem correctionClass_coprime : ∀ i : Fin 11,
    (correctionClass (i.val+1)).Coprime 23 := by
  decide +kernel

/-- In order of the roots t = 1,...,11, the eleven displayed classes
are exactly those giving the corresponding corrections. Every row
occurs at infinitely many primes. -/
theorem all_eleven_corrections {B : ℕ → ℕ}
    (roots : ∀ p : ℕ, 138240 ≤ p → p.Prime → ∀ t : ℤ, 1 ≤ t ∧ t ≤ 11 →
      23 ∣ 8*(p:ℤ)+t^2 → 23*(B p:ℤ) = 8*(p:ℤ)+t^2) :
    (List.range 11).map (fun i => correctionClass (i+1)) =
      [20,11,19,21,17,7,14,15,10,22,5] ∧
    ∀ t : ℕ, 1 ≤ t → t ≤ 11 →
      (∀ p ≥ 138240, p.Prime → (23*B p = 8*p+t^2 ↔ p % 23 = correctionClass t)) ∧
      Set.Infinite {p : ℕ | p.Prime ∧ p % 23 = correctionClass t ∧ 23*B p = 8*p+t^2} := by
  refine ⟨by decide +kernel,?_⟩
  intro t ht ht'
  have exactClass (p : ℕ) (hbig : 138240 ≤ p) (hp : p.Prime) :
      23*B p = 8*p+t^2 ↔ p % 23 = correctionClass t := by
    unfold correctionClass
    constructor
    · intro he
      omega
    · intro he
      have hd : 23 ∣ 8*p+t^2 := by omega
      have heq := roots p hbig hp t ⟨by omega,by omega⟩ (by exact_mod_cast hd)
      exact_mod_cast heq
  refine ⟨exactClass,Nat.frequently_atTop_iff_infinite.mp ?_⟩
  rw [frequently_atTop]
  intro n
  have hc : (correctionClass t).Coprime 23 := by
    have h := correctionClass_coprime ⟨t-1,by omega⟩
    simpa only [Nat.sub_add_cancel ht] using h
  obtain ⟨p,hp,hprime,hres⟩ := Nat.forall_exists_prime_gt_and_modEq (max n 138240)
    (by decide : (23:ℕ) ≠ 0) hc
  have hr : p % 23 = correctionClass t := hres.trans
    (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : (0:ℕ) < 23)))
  exact ⟨p,by omega,hprime,hr,(exactClass p (by omega) hprime).mpr hr⟩

end GrossCrossings.Directional
