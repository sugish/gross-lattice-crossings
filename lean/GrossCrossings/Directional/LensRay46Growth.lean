import GrossCrossings.Directional.LensPrimary46
import GrossCrossings.Directional.LensCofinal42

/-! # A progression of exponents with diverging jumps in actual TC

Write T(m) for the reduced complexity of the scalar lens space in
dimension 2m+1. Put b = 1 + p² j and m = p^((2p-1)b). Then

    T(m) - T(m-1) ≥ 2(p-1)b + 2.

The signed difference tends to positive infinity along this explicit
sequence. No monotonicity assertion about all the other m is needed.
-/

noncomputable section
namespace GrossCrossings.Directional.LensRay46Growth

open LensProfile31 LensSkeleton36 LensPrimary46 Filter

variable {p : ℕ}

def exponent (p j : ℕ) : ℕ := (2*p-1)*(1+p^2*j)
def index (p j : ℕ) : ℕ := p ^ exponent p j

theorem exponent_eq (hp : p.Prime) (j : ℕ) :
    exponent p j = 2*(stride p j * (p-1)) + stride p j := by
  have he : 2*p-1 = 2*(p-1)+1 := by have := hp.two_le; omega
  rw [exponent, he, stride]
  ring

theorem increasing (hp : p.Prime) : StrictMono (index p) := by
  intro i j hij
  apply Nat.pow_lt_pow_right hp.one_lt
  unfold exponent
  have := hp.two_le
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hij (pow_pos hp.pos 2)) _) (by omega)

theorem ready [NeZero p] (hp : p.Prime) (ho : Odd p) (j : ℕ) :
    LensCofinal42.Ready p (stride p j) :=
  (LensJoinAudit41.families_iff hp ho).mp
    (LensCriterion45.families hp ho (comparisons hp ho)) j

/-- The natural lower bound also proves the signed jump is nonnegative. -/
theorem lower (hp : p.Prime) (ho : Odd p) (j : ℕ) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    2*(1+p^2*j)*(p-1)+2 ≤ (T p (index p j)).toNat - (T p (index p j-1)).toNat := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [index,exponent_eq hp,Nat.mul_assoc]
  exact LensCofinal42.jump hp ho (by omega) (ready hp ho j)

def jump (p : ℕ) [NeZero p] (j : ℕ) : ℤ :=
  ((T p (index p j)).toNat : ℤ) - ((T p (index p j-1)).toNat : ℤ)

theorem signed_lower (hp : p.Prime) (ho : Odd p) (j : ℕ) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    ((2*(1+p^2*j)*(p-1)+2 : ℕ) : ℤ) ≤ jump p j := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have h := lower hp ho j
  unfold jump
  omega

/-- Exact integer form of the linear lower bound in the exponent. -/
theorem slope (hp : p.Prime) (ho : Odd p) (j : ℕ) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    (2*(p:ℤ)-2) * exponent p j ≤ (2*(p:ℤ)-1) * (jump p j - 2) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have h := signed_lower hp ho j
  have h₀ : 2 ≤ (p:ℤ) := by exact_mod_cast hp.two_le
  have h₁ : 1 ≤ p := hp.pos
  have h₂ : 1 ≤ 2*p := by omega
  unfold exponent
  push_cast [Nat.cast_sub h₁, Nat.cast_sub h₂] at h ⊢
  calc
    _ = (2*(p:ℤ)-1) * (2*(1+(p:ℤ)^2*j)*(p-1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by omega)

theorem diverges (hp : p.Prime) (ho : Odd p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    Tendsto (jump p) atTop atTop := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  apply tendsto_atTop.2
  intro z
  filter_upwards [eventually_ge_atTop z.toNat] with j hj
  apply le_trans _ (signed_lower hp ho j)
  have hb : j ≤ p^2*j := Nat.le_mul_of_pos_left _ (pow_pos hp.pos 2)
  have hc : 2*(1+p^2*j) ≤ 2*(1+p^2*j)*(p-1) :=
    Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.one_lt)
  omega

#print axioms increasing
#print axioms lower
#print axioms signed_lower
#print axioms slope
#print axioms diverges

end GrossCrossings.Directional.LensRay46Growth
