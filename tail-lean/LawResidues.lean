import LawSquare
import LawCRT
import LawCount

/-!
# From independent signs to the arithmetic unit classes

The probability is over the units modulo 24 times the product of the
chosen primes. The event is read at a common integer representative
through its unit class modulo 24 and the solvability of y² + 6p = 0
modulo each of those primes. This is a finite counting identity.
-/

noncomputable section
namespace LowerLaw
open scoped Classical

private def negSix (q : ℕ) (hq : Nat.Prime q ∧ 5 ≤ q) : (ZMod q)ˣ := by
  let : Fact q.Prime := ⟨hq.1⟩
  refine Units.mk0 (-6) (neg_ne_zero.mpr ?_)
  rw [ne_eq, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
  intro hd
  rcases hq.1.dvd_mul.mp (show q ∣ 2 * 3 from hd) with h|h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private theorem six_sign {q : ℕ} (hq : Nat.Prime q ∧ 5 ≤ q)
    (u : (ZMod q)ˣ) (p : ℕ) (hu : u.val = p) :
    sign (negSix q hq) u = true ↔ ∃ y : ℤ, (q:ℤ) ∣ y^2 + 6 * (p:ℤ) := by
  let : Fact q.Prime := ⟨hq.1⟩
  rw [sign_true_iff]
  change IsSquare ((-6 : ZMod q) * u.val) ↔ _
  rw [hu]
  have hy (y : ℤ) : (q:ℤ) ∣ y^2 + 6 * (p:ℤ) ↔
      (-6 : ZMod q) * (p : ZMod q) = (y : ZMod q) * y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sq, neg_mul, ← eq_neg_iff_add_eq_zero, eq_comm]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z.val, (hy _).mpr (by rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact hz)⟩
  · rintro ⟨z, hz⟩
    exact ⟨(z : ZMod q), (hy z).mp hz⟩

private theorem equiv_prob {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (P : B → Prop) :
    ((Finset.univ.filter (fun a : A => P (e a))).card : ℝ) / Fintype.card A =
      ((Finset.univ.filter P).card : ℝ) / Fintype.card B := by
  let E : {a // P (e a)} ≃ {b // P b} :=
    Equiv.subtypeEquiv e (fun _ => Iff.rfl)
  rw [← Fintype.card_subtype, ← Fintype.card_subtype,
    Fintype.card_congr E, Fintype.card_congr e]

variable (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q)
  (P : (ZMod 24)ˣ → (ℕ → Bool) → Prop)

/-- Pull the sign event back to one invertible residue class. -/
def pulled (u : (ZMod (24 * ∏ q ∈ Q, q))ˣ) : Prop :=
  P (unitCRT Q hQ u).1
    (extend Q (fun i => sign (negSix i.val (hQ i i.property)) ((unitCRT Q hQ u).2 i)))

/-- Uniform unit classes and uniform independent signs give the same
probability for every event, including events involving the class at 24. -/
theorem pull_prob [NeZero (24 * ∏ q ∈ Q, q)] :
    ((Finset.univ.filter (pulled Q hQ P)).card : ℝ) /
      Fintype.card (ZMod (24 * ∏ q ∈ Q, q))ˣ = sample Q P := by
  let : ∀ i : ↥Q, Fact (Nat.Prime i.val) := fun i => ⟨(hQ i i.property).1⟩
  let c := fun i : ↥Q => negSix i.val (hQ i i.property)
  let R := fun z : (ZMod 24)ˣ × (∀ i : ↥Q, (ZMod i.val)ˣ) =>
    P z.1 (extend Q (fun i => sign (c i) (z.2 i)))
  exact (equiv_prob (unitCRT Q hQ) R).trans
    (signs_prob (fun i : ↥Q => i.val) (fun i => (hQ i i.property).2) c
      (fun a b => P a (extend Q b)))

/-- A representative supplies all coordinates at once. The Boolean
function is false outside the chosen finite set. -/
theorem pulled_iff (u : (ZMod (24 * ∏ q ∈ Q, q))ˣ)
    (p : ℕ) (hu : u.val = p) (a : (ZMod 24)ˣ) (ha : a.val = p)
    (e : ℕ → Bool)
    (he : ∀ q ∈ Q, e q = true ↔ ∃ y : ℤ, (q:ℤ) ∣ y^2 + 6 * (p:ℤ))
    (hout : ∀ q, q ∉ Q → e q = false) :
    pulled Q hQ P u ↔ P a e := by
  have ha' : (unitCRT Q hQ u).1 = a := Units.ext ((unitCRT_fst Q hQ u p hu).trans ha.symm)
  have he' : extend Q (fun i => sign (negSix i.val (hQ i i.property))
      ((unitCRT Q hQ u).2 i)) = e := by
    funext q
    by_cases hq : q ∈ Q
    · rw [extend, dite_eq_left hq]
      exact Bool.eq_iff_iff.mpr ((six_sign (hQ q hq) _ p
        (unitCRT_snd Q hQ u p hu ⟨q,hq⟩)).trans (he q hq).symm)
    · rw [extend, dite_eq_right hq, hout q hq]
  rw [pulled, ha', he']

end LowerLaw
end

#print axioms LowerLaw.pull_prob
#print axioms LowerLaw.pulled_iff
