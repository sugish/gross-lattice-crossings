import GrossCrossings.Directional.TailJumps

/-!
Finite implications used in the mass-boundary note. The distributional
identification, asymptotics and the existence of prime blocks are external.
-/

namespace GrossCrossings.Directional.Tail

noncomputable section
open Row

def advanceA (i : Row) : ℕ := if i = seven17 then 0 else 1
def advanceB (i : Row) : ℕ := if i = q17 then 0 else 1

/-- The two coordinates for a finite string, before and after its events. -/
inductive Block : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
| empty (a b : ℕ) : Block a b 0 a b
| next {a b k c d : ℕ} (h : Block a b k c d) (i : Row) :
    Block a b (k+1) (c + advanceA i) (d + advanceB i)

theorem single_block {i : Row} {q : ℕ} {y : ℝ} (hq : Good i q)
    (hx : 20 < point i q) (hy : point i q < y) (hz : y ≤ point i q + 1/75) :
    Block (N (point i q)) (N' (point i q)) 1 (N y) (N' y) := by
  obtain ⟨h₁,h₂⟩ := step_counts hq hx hy hz
  rw [h₁, h₂]
  exact Block.next (Block.empty _ _) i

private theorem weight_add (a k : ℕ) :
    weight (a+k) = weight a * (1/2:ℝ)^k := by
  unfold weight
  rw [← add_assoc, pow_add]

private theorem weight_half (a k : ℕ) (hk : k ≤ 1) :
    weight a / 2 ≤ weight (a+k) := by
  have ha : 0 < weight a := by unfold weight; positivity
  rcases Nat.eq_zero_or_pos k with h | h
  · rw [h, add_zero]
    linarith
  · have he : k = 1 := by omega
    rw [he, weight_add, pow_one]
    linarith

/-- At most 1 - 2^(-m) of the remaining probability can be removed. -/
theorem block_bound {a b m c d : ℕ} (h : Block a b m c d) :
    (weight a + weight b) * (1/2:ℝ)^m ≤ weight c + weight d := by
  induction h with
  | empty => simp
  | @next k c d _ i ih =>
    have hc := weight_half c (advanceA i) (by unfold advanceA; split <;> decide)
    have hd := weight_half d (advanceB i) (by unfold advanceB; split <;> decide)
    rw [pow_succ, ← mul_assoc]
    linarith

/-- Both extremes in the block argument follow from repeated single rows. -/
theorem repeated_blocks (a b m : ℕ) :
    Block a b m (a+m) (b+m) ∧ Block a b m a (b+m) ∧
    weight (a+m) + weight (b+m) = (weight a + weight b) * (1/2:ℝ)^m ∧
    weight a + weight b - (weight a + weight (b+m)) =
      weight b * (1 - (1/2:ℝ)^m) := by
  have hs : Block a b m (a+m) (b+m) ∧ Block a b m a (b+m) := by
    induction m with
    | zero => exact ⟨Block.empty a b, Block.empty a b⟩
    | succ k ih => exact ⟨Block.next ih.1 q13, Block.next ih.2 seven17⟩
  refine ⟨hs.1, hs.2, ?_, ?_⟩ <;> rw [weight_add] <;> try rw [weight_add]
  all_goals ring

/-- Apply to D(n) = 256 C(n) - 25 n. The two hypotheses are the
positive divergence and sublinear upper bound supplied by the paper. -/
theorem drift_excludes_period (D : ℕ → ℤ)
    (hg : ∀ b : ℤ, ∃ N : ℕ, ∀ n ≥ N, b < D n)
    (hs : ∀ p : ℕ, ∃ N : ℕ, ∀ n ≥ N, (p:ℤ) * D n < n) :
    ¬ ∃ p N : ℕ, 0 < p ∧ ∀ n ≥ N,
        D (n+p+1) - D (n+p) = D (n+1) - D n := by
  rintro ⟨p,N,hp,h⟩
  obtain ⟨N₁, h₁⟩ := hg 0
  obtain ⟨N₂, h₂⟩ := hs (2*p)
  let a := N + N₁ + N₂ + 1
  let u := D (a+p) - D a
  have step : ∀ n ≥ a, D (n+p) = D n + u := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => unfold u; omega
    | succ n hn ih =>
      have ht := h n (by unfold a at *; omega)
      rw [show n+1+p = n+p+1 by omega]
      omega
  have seq : ∀ k : ℕ, D (a+k*p) = D a + (k:ℤ)*u := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← add_assoc, step _ (by omega), ih, Nat.cast_succ]
      ring
  by_cases hu : u ≤ 0
  · obtain ⟨k,hk⟩ := hg (D a)
    have hle : k ≤ a+k*p := by have := Nat.mul_le_mul_left k hp; omega
    have hh := hk _ hle
    rw [seq] at hh
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) hu
    omega
  · have hi := h₂ (a+a*p) (by unfold a; omega)
    have ha := h₁ a (by unfold a; omega)
    rw [seq] at hi
    push_cast at hi
    have hlow : (a:ℤ) ≤ (a:ℤ)*u := by
      exact le_mul_of_one_le_right (by omega) (by omega)
    have hpa : (a:ℤ) ≤ (a:ℤ)*p := le_mul_of_one_le_right (by omega) (by omega)
    have hm := mul_le_mul_of_nonneg_left hlow (Int.natCast_nonneg p)
    have hn := mul_nonneg (Int.natCast_nonneg p) ha.le
    nlinarith

end
end GrossCrossings.Directional.Tail

namespace GrossCrossings.Directional.Tail

/-! The four arguments are differences of multiplicities for pairs
of characters. Choose the representative with value +1 at 13 and
order the signs at 5 and 7 as (++), (+-), (-+), (--). -/
def branchSample (u v w z : ℤ) (k : ℕ) : ℤ :=
  3^k * (u+v+w+z) + (u+v-w-z) + 5^k * (u-v+w-z) + 25^k * (u-v-w+z)

/-- A nonzero multiplicity difference cannot make the whole exponential
coefficient vanish. Only four integer samples are required. -/
theorem branch_samples (u v w z : ℤ) :
    (∀ k : ℕ, k < 4 → branchSample u v w z k = 0) ↔
      u = 0 ∧ v = 0 ∧ w = 0 ∧ z = 0 := by
  constructor
  · intro h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    norm_num [branchSample] at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩ k _
    simp [branchSample]

end GrossCrossings.Directional.Tail
