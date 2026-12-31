import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Multiplicity

/-! # The primary comparison over a prime power

Group all subsets by cardinality. The intermediate layers have multiplicity
divisible by the prime, so their sums vanish in any additive commutative
monoid when the common value in each such layer is killed by that prime.
-/

namespace GrossCrossings.Directional.LensCancel40

open Finset

variable {A : Type*} [AddCommMonoid A] {p b P : ℕ}

theorem by_card (f : Finset (Fin P) → A) :
    (∑ I, f I) = ∑ s ∈ range (P + 1), ∑ I ∈ powersetCard s univ, f I := by
  rw [← powerset_univ, sum_powerset, card_univ, Fintype.card_fin]

theorem layer (f : Finset (Fin P) → A) (s : ℕ) (u : A)
    (hs : ∀ I, I.card = s → f I = u) :
    (∑ I ∈ powersetCard s univ, f I) = P.choose s • u := by
  calc
    _ = ∑ _I ∈ powersetCard s (univ : Finset (Fin P)), u :=
      sum_congr rfl fun I hI => hs I (mem_powersetCard.mp hI).2
    _ = _ := by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin]

/-- The mixed layer at a given cardinality contributes zero. -/
theorem mixed (hp : p.Prime) (hP : P = p^b) (f : Finset (Fin P) → A)
    {s : ℕ} (hs : 0 < s) (hs' : s < P) (u : A)
    (hu : ∀ I, I.card = s → f I = u) (hk : p • u = 0) :
    (∑ I ∈ powersetCard s univ, f I) = 0 := by
  have hd : p ∣ P.choose s := by
    rw [hP]
    exact hp.dvd_choose_pow hs.ne' (hs'.ne.trans_eq hP)
  obtain ⟨k, h⟩ := hd
  rw [layer f s u hu, h, Nat.mul_comm, mul_smul, hk, smul_zero]

/-- Only equality within each mixed layer is assumed. The two endpoint
values may be arbitrary, and no cancellation law on the monoid is needed. -/
theorem cancel (hp : p.Prime) (hP : P = p^b) (f : Finset (Fin P) → A)
    (hsame : ∀ I J, 0 < I.card → I.card < P → I.card = J.card → f I = f J)
    (hkill : ∀ I, 0 < I.card → I.card < P → p • f I = 0) :
    (∑ I, f I) = f univ + f ∅ := by
  have hpos : 0 < P := hP.symm ▸ Nat.pow_pos hp.pos
  have hmid : (∑ s ∈ range P, ∑ I ∈ powersetCard s univ, f I) = f ∅ := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hpos)]
    · rw [powersetCard_zero, sum_singleton]
    · intro s hs hs₀
      have hlt := mem_range.mp hs
      obtain ⟨I, hI⟩ := exists_subset_card_eq (s := (univ : Finset (Fin P)))
        (n := s) (by simpa using hlt.le)
      have hi : I.card = s := hI.2
      have hl : 0 < I.card := hi.symm ▸ Nat.pos_of_ne_zero hs₀
      have hr : I.card < P := hi.trans_lt hlt
      exact mixed hp hP f (Nat.pos_of_ne_zero hs₀) hlt (f I)
        (fun J hJ => (hsame I J hl hr (hi.trans hJ.symm)).symm) (hkill I hl hr)
  have hfull : powersetCard P (univ : Finset (Fin P)) = {univ} := by
    simpa only [card_univ, Fintype.card_fin] using powersetCard_self (univ : Finset (Fin P))
  rw [by_card, sum_range_succ, hmid, hfull, sum_singleton, add_comm]

/-- From the subset expansion (2) to the pure comparison (1) in
`lens-primary-v40.md`. The full subset corresponds to the first factor. -/
theorem primary (hp : p.Prime) (hP : P = p^b) (f : Finset (Fin P) → A) (u : ℕ → A)
    {Z X₁ X₂ : A} (hz : Z = ∑ I, f I) (h₁ : f univ = X₁) (h₂ : f ∅ = X₂)
    (hsame : ∀ I, 0 < I.card → I.card < P → f I = u I.card)
    (hkill : ∀ s, 0 < s → s < P → p • u s = 0) : Z = X₁ + X₂ := by
  rw [hz, ← h₁, ← h₂]
  apply cancel hp hP f
  · intro I J hl hr he
    rw [hsame I hl hr, hsame J (he ▸ hl) (he ▸ hr), he]
  · intro I hl hr
    rw [hsame I hl hr, hkill _ hl hr]

#print axioms by_card
#print axioms layer
#print axioms mixed
#print axioms cancel
#print axioms primary

end GrossCrossings.Directional.LensCancel40
