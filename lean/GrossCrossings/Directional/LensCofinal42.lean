import GrossCrossings.Directional.LensJoinRealize41
import GrossCrossings.Directional.LensCeiling32

/-!
# One join family gives one quantitative jump

The argument from a family to a jump works at every positive integer b.
It uses no frame hypothesis or choice of an arithmetic progression.
Consequently a cofinal set of successful b suffices.
-/

namespace GrossCrossings.Directional.LensCofinal42

open LensSphere31 LensProfile31 LensJoinRealize41

variable {p b : ℕ}

/-- The geometric input for a single b. -/
def Ready (p b : ℕ) [NeZero p] : Prop :=
  let c := b*(p-1)
  let q := p^(2*c+b)
  letI : Fintype (C p) := Fintype.ofFinite _
  Nonempty (Family p (q*2) (p^b) (2*c-2))

section

variable [NeZero p]

theorem before (hp : p.Prime) (ho : Odd p) (hb : 1 ≤ b) (hf : Ready p b) :
    let c := b*(p-1)
    let q := p^(2*c+b)
    T p (q-1) ≤ ((2*(2*q-c)-1 : ℕ) : ℕ∞) := by
  classical
  let _ : Fintype (C p) := Fintype.ofFinite _
  let _ : Nontrivial (C p) := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [Complex.card_rootsOfUnity p]
    exact hp.one_lt)
  intro c q
  obtain ⟨D⟩ := hf
  let A := (realize hp ho hb D).calculation (LensBorsuk39.rank_lt hp hb)
  have hq : 2*c+b < q := Nat.lt_pow_self hp.one_lt
  have hsplit : (2*p^(2*c)-1)*p^b + (p^b-c) = 2*q-c := by
    have he : 2*(2*q-c) = (2*p^(2*c)-1)*(2*p^b) + 2*(p^b-c) := by
      simpa only [Nat.add_sub_cancel_left, Nat.add_sub_cancel] using
        (LensCellDims36.dims hp hb).split
    rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc] at he
    omega
  have hd : LensData31.Difference p q ((2*p^(2*c)-1)*p^b + (p^b-c)) :=
    LensRestriction38.difference
      (hsplit.symm ▸ (show q+2 ≤ 2*q-c by omega)) (A.equal hp (Nat.sub_le _ _))
  rw [hsplit] at hd
  unfold T
  rw [Nat.sub_add_cancel (show 1 ≤ q by omega)]
  exact LensDiffPlan31.from_difference hp ho (by omega) hd

/-- A single family forces a jump of at least 2b(p-1)+2 in reduced TC. -/
theorem jump (hp : p.Prime) (ho : Odd p) (hb : 1 ≤ b) (hf : Ready p b) :
    let c := b*(p-1)
    let q := p^(2*c+b)
    2*c+2 ≤ (T p q).toNat - (T p (q-1)).toNat := by
  intro c q
  have hq : 2*c+b < q := Nat.lt_pow_self hp.one_lt
  have h₀ : (T p (q-1)).toNat ≤ 2*(2*q-c)-1 := by
    apply ENat.natCast_le_natCast.mp
    rw [ENat.natCast_toNat (LensCeiling32.finite hp ho _)]
    exact before hp ho hb hf
  have h₁ : (T p q).toNat = 4*q+1 := by
    unfold q
    rw [LensPowers32.at_powers hp ho]
    simp
  omega

end

theorem unbounded_nat (hp : p.Prime) (ho : Odd p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    (∀ J : ℕ, ∃ b : ℕ, J < b ∧ Ready p b) →
    ∀ L M : ℕ, ∃ a : ℕ, 1 ≤ a ∧ L < p^a ∧
      M < (T p (p^a)).toNat - (T p (p^a-1)).toNat := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  intro h L M
  obtain ⟨b,hb,hf⟩ := h (L+M)
  let c := b*(p-1)
  have hc : b ≤ c := Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.one_lt)
  have hq : 2*c+b < p^(2*c+b) := Nat.lt_pow_self hp.one_lt
  exact ⟨2*c+b, by omega, by omega, lt_of_lt_of_le (by omega : M < 2*c+2)
    (jump hp ho (by omega) hf)⟩

#print axioms before
#print axioms jump
#print axioms unbounded_nat
end GrossCrossings.Directional.LensCofinal42
