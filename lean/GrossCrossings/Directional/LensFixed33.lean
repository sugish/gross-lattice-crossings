import GrossCrossings.Directional.LensVanishPower33
import GrossCrossings.Directional.LensOrder33

/-!
# A fixed odd prime-power order

The index exponent is a = (e - 1 + B) + d. Here B counts the blocks
in the filtration budget, and d counts digits available for carries.
As for prime order, only the spectral data and their geometric
interpretation remain hypotheses.
-/

namespace GrossCrossings.Directional.LensFixed33

open LensProfile31 LensTransfer31
open LensData31 (Difference)

def index (e B d : ℕ) : ℕ := e - 1 + B + d

def saving (p B : ℕ) : ℕ := 1 + B * (p - 1)

structure Layer (p e B d : ℕ) [NeZero p] where
  R : Type
  A : Type
  [rr : CommRing R]
  [ra : CommRing A]
  φ : R →+* A
  F : ℕ → Ideal R
  X : R
  Y : R
  E : R
  t : R
  descending : Antitone F
  multiply : Multiplicative F
  cutoff : F (2 * saving p B - 1) = ⊥
  rank : t ∈ F 1
  invariant : Jump F t (2 * (p - 1))
  transfer : (p : R) ^ e * X = t * X
  error : E ^ e ∈ F 2
  first : φ X ^ (p ^ d) = 0
  second : φ Y ^ (p ^ d) = 0
  section_of_vanishing :
    φ (X + Y + E) ^ (2 * p ^ d - 1) = 0 →
    Difference (p ^ e) (p ^ index e B d) (2 * p ^ index e B d - saving p B)

variable {p e u B d : ℕ} [NeZero p]

theorem gap (hp : p.Prime) (ho : Odd p) (he : 1 ≤ e) (hu : e ≤ p ^ u)
    (hB : 1 ≤ B) (hd : e * B + e - 1 + u ≤ d) (D : Layer p e B d) :
    T (p ^ e) (p ^ index e B d - 1) + ((2 * saving p B + 2 : ℕ) : ℕ∞)
      ≤ T (p ^ e) (p ^ index e B d) := by
  have h3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨l,hl⟩ := ho
    omega
  have hc : saving p B < p ^ index e B d := by
    have := Nat.le_mul_of_pos_left B he
    apply lt_of_le_of_lt (LensGrowth31.linear_le_pow hp.one_le B)
    exact Nat.pow_lt_pow_right hp.one_lt (by unfold index; omega)
  apply LensOrder33.gap hp ho he hc
  apply D.section_of_vanishing
  let := D.rr
  let := D.ra
  exact LensVanishPower33.euler_power D.φ hp h3 he hu hB hd (C := saving p B) rfl
    D.descending D.multiply D.cutoff D.rank D.invariant D.transfer D.error D.first D.second

/-- Only a single layer per positive B is needed. -/
def Layers (p e u : ℕ) [NeZero p] : Prop :=
  ∀ B : ℕ, 1 ≤ B → Nonempty (Layer p e B (e * B + e - 1 + u))

theorem unbounded (hp : p.Prime) (ho : Odd p) (he : 1 ≤ e) (hu : e ≤ p ^ u)
    (hD : Layers p e u) (N M : ℕ) :
    ∃ a : ℕ, 1 ≤ a ∧ N < p ^ a ∧ T (p ^ e) (p ^ a - 1) + M < T (p ^ e) (p ^ a) := by
  let b := N + M + 1
  let a := index e b (e * b + e - 1 + u)
  have hb : 1 ≤ b := by unfold b; omega
  have hba : b ≤ a := by unfold a index; omega
  obtain ⟨D⟩ := hD b hb
  have hg := gap hp ho he hu hb le_rfl D
  have hM : M < 2 * saving p b + 2 := by
    have := Nat.le_mul_of_pos_right b (by have := hp.two_le; omega : 0 < p - 1)
    unfold saving
    unfold b at *
    omega
  have hn : N < p ^ a := (show N < b by unfold b; omega).trans
    (hba.trans_lt (Nat.lt_pow_self hp.one_lt))
  refine ⟨a, hb.trans hba, hn, ?_⟩
  have hfin : T (p ^ e) (p ^ a - 1) ≠ ⊤ := by
    have hle : T (p ^ e) (p ^ a - 1) ≤ T (p ^ e) (p ^ a) :=
      le_trans le_self_add hg
    rw [LensOrder33.at_power hp ho he a] at hle
    exact (lt_of_le_of_lt hle (WithTop.coe_lt_top _)).ne
  apply lt_of_lt_of_le _ hg
  rw [← ENat.natCast_toNat hfin, ← Nat.cast_add, ← Nat.cast_add]
  exact ENat.natCast_lt_natCast.mpr (Nat.add_lt_add_left hM _)

#print axioms gap
#print axioms unbounded

end GrossCrossings.Directional.LensFixed33
