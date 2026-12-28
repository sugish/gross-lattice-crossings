import GrossCrossings.Directional.PartnerIncidenceSmooth
import GrossCrossings.Directional.PartnerScaleMean
import GrossCrossings.Directional.BlockUnitMobius

/-!
# Möbius expansion of the actual smooth partner count

A bounded support interval suffices. Every integer sum is finite on
that support, even when negative representatives or zero are present.
Divisibility of n is imposed by reindexing n = b k over all integers.
-/

namespace GrossCrossings.Directional.PartnerScale
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

/-- Periodization at positive width δ, with integer period one. -/
def periodized (ψ : ℝ → ℝ) (δ y : ℝ) : ℝ := ∑' n : ℤ, ψ ((y - n) / δ)

def representatives (A B δ y : ℝ) : Finset ℤ := Icc ⌈y - B * δ⌉ ⌊y - A * δ⌋

variable {A B δ y : ℝ} {ψ : ℝ → ℝ} {E b : ℕ}

theorem zero_off_representatives (hδ : 0 < δ)
    (hsupp : ∀ t, ψ t ≠ 0 → A ≤ t ∧ t ≤ B)
    (n : ℤ) (hn : n ∉ representatives A B δ y) : ψ ((y - n) / δ) = 0 := by
  by_contra h
  obtain ⟨hl, hu⟩ := hsupp _ h
  rw [le_div_iff₀ hδ] at hl
  rw [div_le_iff₀ hδ] at hu
  apply hn
  rw [representatives, mem_Icc, Int.ceil_le, Int.le_floor]
  constructor <;> linarith only [hl, hu]

theorem periodized_summable (y : ℝ) (hδ : 0 < δ)
    (hsupp : ∀ t, ψ t ≠ 0 → A ≤ t ∧ t ≤ B) :
    Summable (fun n : ℤ => ψ ((y - n) / δ)) :=
  (hasSum_sum_of_ne_finset_zero (s := representatives A B δ y)
    (zero_off_representatives hδ hsupp)).summable

theorem unit_summable (E : ℕ) (y : ℝ) (hδ : 0 < δ)
    (hsupp : ∀ t, ψ t ≠ 0 → A ≤ t ∧ t ≤ B) :
    Summable (fun n : ℤ => if Int.gcd n E = 1 then ψ ((y - n) / δ) else 0) := by
  refine (hasSum_sum_of_ne_finset_zero (s := representatives A B δ y) ?_).summable
  intro n hn
  simp only [zero_off_representatives hδ hsupp n hn, ite_self]

/-- Finite support makes the dilation identity independent of any
conditional rearrangement of the infinite series. -/
theorem multiples_sum (s : Finset ℤ) (f : ℤ → ℝ) (hb : 0 < b)
    (hf : ∀ n ∉ s, f n = 0) :
    (∑ n ∈ s with (b : ℤ) ∣ n, f n) = ∑' k : ℤ, f (b * k) := by
  have hz : (b : ℤ) ≠ 0 := by positivity
  let t := s.filter (fun n => (b : ℤ) ∣ n)
  let g : ℤ → ℤ := fun n => n / b
  have hdiv (n : ℤ) (hn : n ∈ t) : (b : ℤ) * g n = n :=
    Int.mul_ediv_cancel' (mem_filter.mp hn).2
  have hzero : ∀ k ∉ t.image g, f (b * k) = 0 := by
    intro k hk
    apply hf
    intro h
    have hmem : (b : ℤ) * k ∈ t := mem_filter.mpr ⟨h, dvd_mul_right _ _⟩
    exact hk (mem_image.mpr ⟨_, hmem, mul_left_cancel₀ hz (hdiv _ hmem)⟩)
  rw [tsum_eq_sum hzero, sum_image]
  · exact sum_congr rfl fun n hn => congrArg f (hdiv n hn).symm
  · intro i hi j hj hij
    exact (hdiv i hi).symm.trans ((congrArg (fun k => (b : ℤ) * k) hij).trans (hdiv j hj))

theorem unit_periodized (y : ℝ) (hE : 0 < E) (hδ : 0 < δ)
    (hsupp : ∀ t, ψ t ≠ 0 → A ≤ t ∧ t ≤ B) :
    (∑' n : ℤ, if Int.gcd n E = 1 then ψ ((y - n) / δ) else 0) =
      ∑ b ∈ E.divisors, (μ b : ℝ) * periodized ψ (δ / b) (y / b) := by
  let s := representatives A B δ y
  let f : ℤ → ℝ := fun n => ψ ((y - n) / δ)
  have hf : ∀ n ∉ s, f n = 0 := zero_off_representatives hδ hsupp
  have hunit (n : ℤ) : (if Int.gcd n E = 1 then f n else 0) =
      ∑ b ∈ E.divisors, if (b : ℤ) ∣ n then (μ b : ℝ) * f n else 0 := by
    have h := congrArg (fun z : ℝ => z * f n) (BlockUnit.unit_indicator hE.ne' n)
    simpa only [ite_mul, one_mul, zero_mul, sum_mul, Int.isCoprime_iff_gcd_eq_one,
      Int.gcd_comm (E : ℤ) n] using h
  have hz (n : ℤ) (hn : n ∉ s) : (if Int.gcd n E = 1 then f n else 0) = 0 := by
    simp only [hf n hn, ite_self]
  change (∑' n : ℤ, if Int.gcd n E = 1 then f n else 0) = _
  rw [tsum_eq_sum hz]
  simp_rw [hunit]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  have hb' := Nat.pos_of_mem_divisors hb
  have hbr : 0 < (b : ℝ) := by positivity
  rw [← sum_filter, ← mul_sum, multiples_sum s f hb' hf, periodized]
  congr 1
  refine tsum_congr fun k => ?_
  dsimp [f]
  congr 1
  push_cast
  field_simp

/-- The original inner sum at the source grid, including both unit
conditions and multiplicities on the partner side. -/
theorem smooth_mobius (s : Finset ℕ) (m : ℕ → ℕ) (D j : ℕ)
    {x R : ℝ} (hx : 0 < x) (hR : 0 < R)
    (hpos : ∀ E ∈ s, 0 < E) (hsupp : ∀ t, ψ t ≠ 0 → A ≤ t ∧ t ≤ B) :
    PartnerIncidence.smooth s m x R ψ D j =
      ∑ E ∈ s.filter (Nat.Coprime D), (m E : ℝ) *
        ∑ b ∈ E.divisors, (μ b : ℝ) *
          periodized ψ (x / R ^ 2 / b) ((E : ℝ) / b * (j / (D : ℝ))) := by
  unfold PartnerIncidence.smooth
  refine sum_congr rfl fun E hE => ?_
  have hu := unit_periodized ((E : ℝ) * (j / (D : ℝ))) (hpos E (mem_filter.mp hE).1)
    (show 0 < x / R ^ 2 by positivity) hsupp
  simp_rw [div_mul_eq_mul_div]
  exact congrArg (fun z : ℝ => (m E : ℝ) * z) hu

end
end GrossCrossings.Directional.PartnerScale
