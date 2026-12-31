import GrossCrossings.Directional.LensMilnor39

/-!
# From the asymmetric BP test to the inverse counting limit

The input `Test` is equation (3) of `lens-minowa-v39.md`. Its topological
proof is not formalized here. The specialization b = A requires no rounding
of the additional factors. In zero-based notation `weight p i` is the
paper's w_{i+1}. In particular, the sum over the extra factors is empty
when there are only two inputs.
-/

namespace GrossCrossings.Directional.LensBPTest42

open Filter Topology LensMilnor39

variable {p r : ℕ} {T : ℕ → ℕ}

/-- The asymmetric detection test at stage n, with M = p^u. -/
def Test (p r : ℕ) (T : ℕ → ℕ) : Prop :=
  ∀ n A b u : ℕ,
    let s := padicValNat p ((A + b).choose b)
    let B := (n - 1) / 2
    1 ≤ n → 1 ≤ A → 1 ≤ b →
    p ^ u ∣ A →
    s * weight p 1 < p ^ u →
    b % (p ^ u) + s * weight p 1 < p ^ u →
    A + s * weight p 0 ≤ B →
    b + s * weight p 1 ≤ B →
    (∀ i ∈ Finset.Ico 2 r, s * weight p i ≤ B) →
    2 * (A + b + ∑ i ∈ Finset.Ico 2 r, (B - s * weight p i)) ≤ T n

private theorem weight_one_le (hp : p.Prime) (hr : 2 ≤ r) :
    weight p 1 ≤ p ^ r - 1 := by
  have hpow : p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  rw [sq] at hpow
  rw [weight, pow_one, Nat.sub_mul, one_mul]
  have := hp.pos
  omega

/-- Set b = A. Divisibility makes the residue zero, and the slack
condition for all weights implies the condition for the second weight. -/
theorem detects (hp : p.Prime) (hr : 2 ≤ r) (h : Test p r T) :
    LensMilnor39.Detects p r T := by
  intro n A u hA hdiv hslack hbox
  let B := (n - 1) / 2
  let s := carries p A
  have hfit : ∀ i < r, A + s * weight p i ≤ B := by
    intro i hi
    have hi' := hbox i hi
    unfold s B
    omega
  have hs : s * weight p 1 < p ^ u :=
    lt_of_le_of_lt (Nat.mul_le_mul_left s (weight_one_le hp hr)) hslack
  have hmod : A % (p ^ u) + s * weight p 1 < p ^ u := by
    rwa [Nat.mod_eq_zero_of_dvd hdiv, zero_add]
  have hn : 1 ≤ n := by
    have := hbox 0 (by omega)
    omega
  have hextra : ∀ i ∈ Finset.Ico 2 r, s * weight p i ≤ B := by
    intro i hi
    have := hfit i (Finset.mem_Ico.mp hi).2
    omega
  have ht := h n A A u
  dsimp only at ht
  rw [show padicValNat p ((A + A).choose A) = s by rw [← two_mul]; rfl] at ht
  have htest := ht hn hA hA hdiv hs hmod (hfit 0 (by omega)) (hfit 1 hr) hextra
  have hsum : (r - 2) * A ≤ ∑ i ∈ Finset.Ico 2 r, (B - s * weight p i) := by
    calc
      (r - 2) * A = ∑ _i ∈ Finset.Ico 2 r, A := by
        rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i hi => by
        have := hfit i (Finset.mem_Ico.mp hi).2
        omega
  calc
    2 * r * A = 2 * (A + A + (r - 2) * A) := by
      rw [← two_mul, ← Nat.add_mul, Nat.add_sub_of_le hr, Nat.mul_assoc]
    _ ≤ _ := (Nat.mul_le_mul_left 2 (Nat.add_le_add_left hsum _)).trans htest

/-- The inverse counting limit, conditional on the BP test and the
dimension bounds. No monotonicity assumption is made. -/
theorem milnor_limit (hp : p.Prime) (hr : 2 ≤ r)
    (hd : ∀ n, 1 ≤ n → n ≤ T n ∧ T n ≤ r * n) (h : Test p r T) :
    Tendsto (fun t : ℕ => ({n : ℕ | 1 ≤ n ∧ T n ≤ t}.ncard : ℝ) / t)
      atTop (𝓝 (1 / (r : ℝ))) :=
  LensMilnor39.milnor_limit hp hr hd (detects hp hr h)

#print axioms detects
#print axioms milnor_limit

end GrossCrossings.Directional.LensBPTest42
