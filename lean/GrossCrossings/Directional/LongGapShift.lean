import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic

/-! A finite covering by prime residue classes gives a run of composites
starting within one period of every sufficiently large anchor. -/

namespace GrossCrossings.Directional.Gap

/-- Choose the shift relative to the anchor so that each covering prime
divides every translated integer in its assigned residue class. -/
theorem shift_with_divisors {D : Finset ℕ} (a : ℕ → ℕ) (q : ℕ)
    (hd : ∀ l ∈ D, Nat.Prime l) :
    ∃ m : ℕ, q ≤ m ∧ m < q + ∏ l ∈ D, l ∧
      ∀ l ∈ D, ∀ i : ℕ, i ≡ a l [MOD l] → l ∣ m + i := by
  let b : ℕ → ℕ := fun l => l - (q + a l) % l
  have hn : ∀ l ∈ D, l ≠ 0 := fun l hl => (hd l hl).ne_zero
  have hp : Set.Pairwise (↑D : Set ℕ) Nat.Coprime :=
    fun l hl r hr hne => (Nat.coprime_primes (hd l hl) (hd r hr)).2 hne
  let k := Nat.chineseRemainderOfFinset b id D hn hp
  have hk : k.val < ∏ l ∈ D, l := Nat.chineseRemainderOfFinset_lt_prod b id hn hp
  refine ⟨q + k.val, Nat.le_add_right _ _, Nat.add_lt_add_left hk q, ?_⟩
  intro l hl i hi
  have he : k.val ≡ b l [MOD l] := k.property l hl
  have hm := he.add ((hi.add_left q).trans (Nat.mod_modEq (q + a l) l).symm)
  have hb : b l + (q + a l) % l = l := Nat.sub_add_cancel (Nat.mod_lt _ (hd l hl).pos).le
  rw [hb, ← add_assoc, add_comm k.val q] at hm
  exact Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl l)))

/-- Every divisor found by the cover is at most the anchor, hence is
strictly smaller than the translated integer at each positive offset. -/
theorem covered_shift {D : Finset ℕ} {a : ℕ → ℕ} {H q : ℕ}
    (hd : ∀ l ∈ D, Nat.Prime l) (hsmall : ∀ l ∈ D, l ≤ q)
    (hc : ∀ i : ℕ, 1 ≤ i → i ≤ H → ∃ l ∈ D, i ≡ a l [MOD l]) :
    ∃ m : ℕ, q ≤ m ∧ m < q + ∏ l ∈ D, l ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ H → ¬Nat.Prime (m + i) := by
  obtain ⟨m,hqm,hm,hdiv⟩ := shift_with_divisors a q hd
  refine ⟨m,hqm,hm,?_⟩
  intro i hi hH
  obtain ⟨l,hl,hres⟩ := hc i hi hH
  exact Nat.not_prime_of_dvd_of_lt (hdiv l hl i hres) (hd l hl).two_le
    (((hsmall l hl).trans hqm).trans_lt (Nat.lt_add_of_pos_right hi))

end GrossCrossings.Directional.Gap
