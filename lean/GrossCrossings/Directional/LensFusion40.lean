import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.Sylow

/-!
# Conjugacy at the least prime divisor

The group-theoretic step of Section 1 of `lens-minowa-v39.md`.
Conjugation on a subgroup of prime order is determined by one generator.
The image of the normalizer has order strictly smaller than the prime,
and its order also divides the ambient group order.
-/

namespace GrossCrossings.Directional.LensFusion40

variable {G : Type*} [Group G] [Finite G] {p : ℕ}

/-- At the least prime divisor, the normalizer fixes every element of the subgroup. -/
theorem normalizer_fixed (H : Subgroup G) (hH : Nat.card H = p) (hp : p.Prime)
    (hmin : p = (Nat.card G).minFac) (g : Subgroup.normalizer (H : Set G)) (x : H) :
    H.normalizerMonoidHom g x = x := by
  by_cases hx : x = 1
  · simp [hx]
  let : Fact p.Prime := ⟨hp⟩
  let A := H.normalizerMonoidHom.range
  let ev : A → H := fun f => f.val x
  have hinj : Function.Injective ev := by
    intro f f' he
    change f.val x = f'.val x at he
    apply Subtype.ext
    apply MulEquiv.ext
    intro z
    obtain ⟨k, hk⟩ := mem_zpowers_of_prime_card (g' := z) hH hx
    rw [← hk, map_zpow, map_zpow, he]
  have hmiss : (1 : H) ∉ Set.range ev := by
    rintro ⟨f, he⟩
    exact hx (f.val.injective (he.trans (map_one f.val).symm))
  let : Finite A := Finite.of_injective ev hinj
  have hsmall : Nat.card A < Nat.card H := by
    let := Fintype.ofFinite H
    let := Fintype.ofFinite A
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_injective_of_notMem ev hinj hmiss
  rw [hH, hmin] at hsmall
  have hd : Nat.card A ∣ Nat.card G :=
    (Subgroup.card_range_dvd H.normalizerMonoidHom).trans
      (Subgroup.card_subgroup_dvd_card _)
  have hone : Nat.card A = 1 :=
    (Nat.coprime_of_lt_minFac Nat.card_pos.ne' hsmall).symm.eq_one_of_dvd hd
  let a : A := ⟨H.normalizerMonoidHom g, g, rfl⟩
  have ha : a = 1 := by
    have ho := orderOf_dvd_natCard a
    rw [hone] at ho
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one ho)
  exact congrArg ev ha

omit [Finite G] in
private theorem mem_normalizer_of_conj (H : Subgroup G) (hH : Nat.card H = p)
    (hp : p.Prime) {g : G} {x y : H} (hx : x ≠ 1) (hg : MulAut.conj g (x : G) = y) :
    g ∈ Subgroup.normalizer (H : Set G) := by
  let : Fact p.Prime := ⟨hp⟩
  have hy : y ≠ 1 := by
    intro he
    apply hx
    apply Subtype.ext
    apply (MulAut.conj g).injective
    simp [hg, he]
  rw [Subgroup.mem_normalizer_iff_conj_image_eq]
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨k, hk⟩ := mem_zpowers_of_prime_card (g' := (⟨v, hv⟩ : H)) hH hx
    have he : (x : G) ^ k = v := congrArg H.subtype hk
    rw [← he, map_zpow, hg]
    exact H.zpow_mem y.property k
  · intro hz
    obtain ⟨k, hk⟩ := mem_zpowers_of_prime_card (g' := (⟨z, hz⟩ : H)) hH hy
    refine ⟨(x : G) ^ k, H.zpow_mem x.property k, ?_⟩
    rw [map_zpow, hg]
    exact congrArg H.subtype hk

/-- Two elements of a subgroup of least prime order cannot be conjugate in
the ambient group unless they are equal. -/
theorem fusion (H : Subgroup G) (hH : Nat.card H = p) (hp : p.Prime)
    (hmin : p = (Nat.card G).minFac) (x y : H) (h : IsConj (x : G) (y : G)) :
    x = y := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  by_cases hx : x = 1
  · apply Subtype.ext
    simpa [hx] using hg
  have hn := mem_normalizer_of_conj (g := g) (y := y) H hH hp hx hg
  have hf := normalizer_fixed H hH hp hmin ⟨g, hn⟩ x
  apply Subtype.ext
  exact (congrArg H.subtype hf).symm.trans hg

/-- A multiplication form useful for stabilizers of cosets of the diagonal. -/
theorem diagonal (H : Subgroup G) (hH : Nat.card H = p) (hp : p.Prime)
    (hmin : p = (Nat.card G).minFac) (x y : H) (g : G) (h : g * x = (y : G) * g) :
    x = y := by
  apply fusion H hH hp hmin
  exact isConj_iff.mpr ⟨g, by rw [h, mul_inv_cancel_right]⟩

#print axioms normalizer_fixed
#print axioms fusion
#print axioms diagonal

end GrossCrossings.Directional.LensFusion40
