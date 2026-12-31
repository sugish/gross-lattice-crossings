import GrossCrossings.Directional.LensJoinRealize41
import GrossCrossings.Directional.LensCeiling32

/-!
# Checking the exact residual hypothesis of the join construction

The frame in `Families` is available for every index. For a fixed odd
prime, the only input below is the existence of the geometric families.
Both complexities are finite and the jump is an ordinary natural number.
-/

namespace GrossCrossings.Directional.LensJoinAudit41

open LensSphere31 LensProfile31 LensSkeleton36 LensJoinRealize41

theorem families_iff {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    Families p ↔ ∀ j : ℕ,
      let b := stride p j
      let c := b*(p-1)
      let q := p^(2*c+b)
      letI : Fintype (C p) := Fintype.ofFinite _
      Nonempty (Family p (q*2) (p^b) (2*c-2)) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  exact ⟨fun hf j => hf j (block hp ho j), fun h j _ => h j⟩

theorem unbounded_nat {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    Families p → ∀ L M : ℕ, ∃ a : ℕ, 1 ≤ a ∧ L < p^a ∧
      M < (T p (p^a)).toNat - (T p (p^a-1)).toNat := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  intro hf L M
  obtain ⟨a,ha,hl,h⟩ := LensJoinRealize41.unbounded hp ho hf L M
  refine ⟨a,ha,hl,?_⟩
  have h' : (T p (p^a-1)).toNat + M < (T p (p^a)).toNat := by
    apply ENat.natCast_lt_natCast.mp
    rw [ENat.natCast_add, ENat.natCast_toNat (LensCeiling32.finite hp ho _),
      ENat.natCast_toNat (LensCeiling32.finite hp ho _)]
    exact h
  omega

#print axioms families_iff
#print axioms unbounded_nat
end GrossCrossings.Directional.LensJoinAudit41
