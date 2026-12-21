import GrossCrossings.Directional.FrobeniusFourier
import GrossCrossings.Directional.FrobeniusGeometric
import GrossCrossings.Directional.FrobeniusUpper
import GrossCrossings.Directional.FrobeniusRadius

/-!
# Short integer relations at the last gap

A missing residue gives total normalized absolute Fourier mass at least one.
If no short character exists, separation and shell counting give strictly
less than one. This discharges the Fourier input to the gap comparison.
The modulus need not be prime.
-/

open Finset
namespace GrossCrossings.Directional.FrobeniusShort

open FrobeniusFourier FrobeniusPhase FrobeniusWitness

variable {ι : Type*} [Fintype ι] {q : ℕ}

private theorem one_factor (h : ℕ) (x y : ι → ℝ) (i : ι) (z : ℝ)
    (hx : ∀ j, 0 ≤ x j) (hb : ∀ j, x j ≤ y j) (hz : 0 ≤ z)
    (hi : x i ≤ z * y i) :
    (∏ j, x j ^ h) ≤ z ^ h * ∏ j, y j ^ h := by
  classical
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun j => y j ^ h)
    (mem_univ i), ← mul_assoc, ← mul_pow]
  have hy (j : ι) : 0 ≤ y j := (hx j).trans (hb j)
  exact mul_le_mul (pow_le_pow_left₀ (hx i) hi _)
    (prod_le_prod (fun j _ => pow_nonneg (hx j) _) fun j _ =>
      pow_le_pow_left₀ (hx j) (hb j) _) (prod_nonneg fun j _ => pow_nonneg (hx j) _)
    (pow_nonneg (mul_nonneg hz (hy i)) _)

variable [Nonempty ι]

theorem small_character [NeZero q] (a N : ι → ℕ) (hN : ∀ i, 0 < N i)
    (r : ZMod q)
    (hx : ∀ u, FrobeniusGap.X a q (Fintype.card ι + 2) N u ≠ r) :
    ∃ t : ZMod q, t ≠ 0 ∧ ∀ i, |phase a N t i| ≤ 50 := by
  classical
  let h := Fintype.card ι + 2
  let s := (univ : Finset (ZMod q)).erase 0
  let B := ∏ i, (N i : ℝ) ^ h
  let F (t : ZMod q) := ∏ i, arc (N i) ((a i : ZMod q) * t) ^ h
  have hB : 0 < B := prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (hN i)) h
  have hm : B ≤ ∑ t ∈ s, F t := by
    refine box_bound h N a r ?_
    intro u
    have hn := hx u
    rw [FrobeniusGap.X_eq] at hn
    exact hn
  by_contra! hn
  have hsep := separated (NeZero.pos q) a N hn
  have hs : ∑ t ∈ s, F t / B < 1 := by
    refine FrobeniusRadius.radius_lt_one s (phase a N) (fun t => F t / B)
      (fun t _ u _ => hsep t u) (fun t ht => hn t (mem_erase.mp ht).1) ?_
    intro t _ i R hR hi
    apply (div_le_iff₀ hB).mpr
    have hb : R ≤ (N i : ℝ) * (|(((a i : ZMod q) * t).valMinAbs : ℝ)| / q) := by
      simpa only [phase, abs_div, abs_mul, Nat.abs_cast, mul_div_assoc] using hi
    refine one_factor h (fun j => arc (N j) ((a j : ZMod q) * t))
      (fun j => (N j : ℝ)) i (1 / (2 * R))
      (fun _ => norm_nonneg _) (fun _ => arc_le _ _) (by positivity) ?_
    rw [div_mul_eq_mul_div, one_mul]
    exact FrobeniusGeometric.arc_le_of_scaled _ _ hR hb
  rw [← sum_div, div_lt_one hB] at hs
  exact hs.not_ge hm

theorem input (a : ι → ℕ) (hq : 0 < q) :
    FrobeniusUpper.FourierInput a q (Fintype.card ι + 2) := by
  let _ : NeZero q := ⟨hq.ne'⟩
  exact fun N hN => small_character a N hN _

/-- A short relation at every threshold up to the last gap. -/
theorem at_threshold {a : ι → ℕ} {L : ℝ} (hp : Primitive a q) (hq : 1 < q)
    (ha : ∀ i, 0 < a i) (haq : ∀ i, a i ≤ q)
    (hL : 0 < L) (hLf : L ≤ f a q) :
    ∃ t : ℕ, 1 ≤ t ∧ t < q ∧ ∃ b : ι → ℤ, ∀ i,
      |(t : ℝ) / q * a i - (b i : ℝ)| ≤
        200 * Fintype.card ι * (Fintype.card ι + (2 : ℝ)) / L * a i := by
  have hR := FrobeniusUpper.short_relation hp hq ha haq
    (show 0 < Fintype.card ι + 2 by omega) rfl (input a (by omega)) hL hLf
  obtain ⟨t, ht, htq, b, hb⟩ := hR
  refine ⟨t, ht, htq, b, fun i => (hb i).trans_eq ?_⟩
  push_cast
  ring

/-- The two-sided estimate for the original gap and actual minimum cost.
The right constant is 200 n (n+2) for n indexed generators besides q. -/
theorem gap_comparison {a : ι → ℕ} (hp : Primitive a q) (hq : 1 < q)
    (ha : ∀ i, 0 < a i) (haq : ∀ i, a i ≤ q) :
    (q : ℝ) / 3 ≤ f a q * D a q ∧
      f a q * D a q ≤ 200 * Fintype.card ι * (Fintype.card ι + (2 : ℝ)) * q := by
  have hq' : 0 < q := by omega
  refine ⟨fD_lower hp hq' ha, ?_⟩
  have hu := FrobeniusUpper.f_mul_D_le hp hq ha haq
    (show 0 < Fintype.card ι + 2 by omega) rfl (input a hq')
  push_cast at hu
  exact hu.trans_eq (by ring)

end GrossCrossings.Directional.FrobeniusShort
