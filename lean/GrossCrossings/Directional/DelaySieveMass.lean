import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-!
# The finite mass of the coprime Selberg sieve

The squarefree support encodes the factor μ(m)². The natural cutoff Z
can be the integer part of a real cutoff. For any nonzero modulus W,
splitting a summation index at its gcd with W bounds the unrestricted
mass by the coprime mass times a divisor sum. For squarefree W that sum
is exactly W / φ(W). No estimate for primes or asymptotic input is used.
-/

namespace GrossCrossings.Directional
open Finset
noncomputable section

/-- The squarefree support excludes zero. -/
def sieveSupport (Z : ℕ) : Finset ℕ :=
  (range (Z+1)).filter Squarefree

/-- Unrestricted Selberg mass G(Z). -/
def sieveMass (Z : ℕ) : ℝ :=
  ∑ m ∈ sieveSupport Z, 1 / (m.totient : ℝ)

/-- Coprime mass G_z(Z), with W the product of the selected primes. -/
def coprimeSieveMass (Z W : ℕ) : ℝ :=
  ∑ m ∈ sieveSupport Z with m.Coprime W, 1 / (m.totient : ℝ)

/-- Complementary divisors of a squarefree number are coprime. -/
theorem sieve_divisor_mass {W : ℕ} (hW : Squarefree W) :
    (∑ b ∈ W.divisors, 1 / (b.totient : ℝ)) = (W:ℝ) / W.totient := by
  have hpos : 0 < W := Nat.pos_of_ne_zero hW.ne_zero
  have ht : (W.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hpos).ne'
  rw [eq_div_iff ht,Finset.sum_mul]
  calc
    _ = ∑ b ∈ W.divisors, ((W/b).totient : ℝ) := by
      apply sum_congr rfl
      intro b hb
      have hB : W / b * b = W := Nat.div_mul_cancel (Nat.mem_divisors.mp hb).1
      have hC := Nat.coprime_of_squarefree_mul (show Squarefree (W/b*b) by rwa [hB])
      have hf : W.totient = (W/b).totient * b.totient := by
        rw [← Nat.totient_mul hC,hB]
      have hb' : (b.totient : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hb)).ne'
      rw [hf,Nat.cast_mul,mul_comm ((W/b).totient : ℝ),← mul_assoc,one_div,
        inv_mul_cancel₀ hb',one_mul]
    _ = _ := by
      rw [Nat.sum_div_divisors W (fun n => (n.totient : ℝ)),← Nat.cast_sum,Nat.sum_totient]

/-- Dropping the joint constraint on the product can only increase the
mass. This step does not need W itself to be squarefree. -/
theorem sieveMass_le_divisor_sum (Z : ℕ) {W : ℕ} (hW : W ≠ 0) :
    sieveMass Z ≤ coprimeSieveMass Z W * ∑ b ∈ W.divisors, 1 / (b.totient : ℝ) := by
  let A := sieveSupport Z
  let B := A.filter (fun n => n.Coprime W)
  let f (m : ℕ) := (m / m.gcd W, m.gcd W)
  let v (u : ℕ × ℕ) : ℝ := 1 / u.1.totient * (1 / u.2.totient)
  have hmul (m) : (f m).1 * (f m).2 = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m W)
  have hinj : Set.InjOn f (A : Set ℕ) := by
    intro m _ n _ h
    exact (hmul m).symm.trans ((congrArg (fun y : ℕ × ℕ => y.1*y.2) h).trans (hmul n))
  have hsub : A.image f ⊆ B ×ˢ W.divisors := by
    intro u hu
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hu
    obtain ⟨hmz,hms⟩ := mem_filter.mp hm
    have hs : Squarefree ((f m).1 * (f m).2) := (hmul m).symm ▸ hms
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨?_,hs.of_mul_left⟩,
      Nat.coprime_div_gcd_of_squarefree hms hW⟩,Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right m W,hW⟩⟩
    exact mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self _ _) (mem_range.mp hmz))
  calc
    sieveMass Z = ∑ u ∈ A.image f, v u := by
      rw [Finset.sum_image hinj]
      apply sum_congr rfl
      intro m hm
      have hs : Squarefree ((f m).1 * (f m).2) := (hmul m).symm ▸ (mem_filter.mp hm).2
      have he := Nat.totient_mul (Nat.coprime_of_squarefree_mul hs)
      rw [hmul] at he
      unfold v
      rw [he,Nat.cast_mul,div_mul_div_comm,one_mul]
    _ ≤ ∑ u ∈ B ×ˢ W.divisors, v u := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro u _ _
      unfold v
      positivity
    _ = _ := by
      unfold coprimeSieveMass
      rw [sum_product,sum_mul_sum]

/-- The mass bound for the conditional sieve. -/
theorem sieveMass_le_coprime (Z : ℕ) {W : ℕ} (hW : Squarefree W) :
    sieveMass Z ≤ coprimeSieveMass Z W * ((W:ℝ) / W.totient) := by
  rw [← sieve_divisor_mass hW]
  exact sieveMass_le_divisor_sum Z hW.ne_zero

end
end GrossCrossings.Directional
