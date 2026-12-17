import GrossCrossings.Directional.CrossRough
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Row masses with a cutoff on the prime label

The individual group bounds and the bound on discarded ordered
pairs are analytic inputs. We keep the excess from repeated factors
as an explicit error and use a prime mass cap for the lower square.
The last estimate uses the factorial bound from the delay equations
as a hypothesis.
-/

namespace GrossCrossings.Directional.CrossRowMass

open Finset GrossCrossings.Directional.CrossRough

noncomputable section

/-- Algebra after evaluating the sieve integrals by the delay equations.
Here x = g(α/a), y = g(1+s), and I is the endpoint difference. -/
theorem telescope {a α s x y I : ℝ}
    (hI : I = α / a * x - (1 + s) * y) :
    x / a - I = (1 - α) / a * x + (1 + s) * y := by
  rw [hI]
  ring

variable {ι κ : Type*}

private theorem expand (S : Finset ι) (b : ι → ℝ) (N B : ℝ)
    (hn : N = (S.card : ℝ)) :
    (∑ i ∈ S, (B - N * b i)^2) =
      N * (B^2 - 2 * B * (∑ i ∈ S, b i) + N * ∑ i ∈ S, b i ^ 2) := by
  have h (i : ι) : (B - N * b i)^2 =
      B^2 - 2 * B * N * b i + N^2 * b i^2 := by ring
  simp only [h, sum_add_distrib, sum_sub_distrib, sum_const,
    nsmul_eq_mul, ← mul_sum, ← hn]
  ring

private theorem cell {N x b r B U : ℝ}
    (hn : 0 < N) (hx : 0 ≤ x) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hcap : N * b ≤ B)
    (hlo : B ≤ N * (x + b + r)) (hhi : N * (x + b + r) ≤ U) :
    (B - N * b)^2 ≤ N^2 * x^2 + 2 * U * N * r ∧
    N^2 * x^2 ≤ (U - N * b)^2 := by
  have hr' := mul_nonneg hn.le hr
  have hb' := mul_nonneg hn.le hb
  have hx' := mul_nonneg hn.le hx
  have hlo' : B - N * b ≤ N * x + N * r := by linarith
  have hhi' : N * x ≤ U - N * b := by linarith
  constructor
  · have h := pow_le_pow_left₀ (sub_nonneg.mpr hcap) hlo' 2
    have hk : 2 * (N * x) + N * r ≤ 2 * U := by linarith
    linarith only [h, mul_le_mul_of_nonneg_right hk hr']
  · rw [← mul_pow]
    exact pow_le_pow_left₀ hx' hhi' 2

/-- G counts good ordered pairs with the factor N included.
The exact bad mass costs ε, while a total excess R costs at most 2UR.
No pointwise saving on the excess is required. -/
theorem mass_bounds (S : Finset ι) (F : ι → Finset κ) (w : κ → ℝ)
    (ok : κ → κ → Prop) [DecidableRel ok] (b r : ι → ℝ)
    {N B U K d V G ε : ℝ} (hn : N = (S.card : ℝ)) (hp : 0 < N)
    (hd : d = ∑ i ∈ S, b i) (hV : V = N * ∑ i ∈ S, b i ^ 2)
    (hG : G = N * ∑ i ∈ S, good F w ok i)
    (hw : ∀ i ∈ S, ∀ a ∈ F i, 0 ≤ w a)
    (hb : ∀ i ∈ S, 0 ≤ b i) (hr : ∀ i ∈ S, 0 ≤ r i)
    (hK : K ≤ B) (hcap : ∀ i ∈ S, N * b i ≤ K)
    (hlo : ∀ i ∈ S, B ≤ N * (mass F w i + b i + r i))
    (hhi : ∀ i ∈ S, N * (mass F w i + b i + r i) ≤ U)
    (hbad : N * (∑ i ∈ S, bad F w ok i) ≤ ε) :
    B^2 - 2 * B * d + V - 2 * U * (∑ i ∈ S, r i) - ε ≤ G ∧
    G ≤ U^2 - 2 * U * d + V ∧ d^2 ≤ V ∧ V ≤ K * d := by
  have hx (i : ι) (hi : i ∈ S) : 0 ≤ mass F w i :=
    sum_nonneg (hw i hi)
  have hcell (i : ι) (hi : i ∈ S) :=
    cell hp (hx i hi) (hb i hi) (hr i hi) ((hcap i hi).trans hK)
      (hlo i hi) (hhi i hi)
  have h1 := sum_le_sum fun i hi => (hcell i hi).1
  have h2 := sum_le_sum fun i hi => (hcell i hi).2
  rw [expand S b N B hn, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← hd, ← hV] at h1
  rw [expand S b N U hn, ← mul_sum, ← hd, ← hV] at h2
  have h3 : 0 ≤ N * ∑ i ∈ S, bad F w ok i := by
    apply mul_nonneg hp.le
    refine sum_nonneg fun i hi => sum_nonneg fun a ha => sum_nonneg fun c hc => ?_
    split
    · exact le_rfl
    · exact mul_nonneg (hw i hi a ha) (hw i hi c hc)
  have hs : N * (∑ i ∈ S, (mass F w i)^2) =
      G + N * ∑ i ∈ S, bad F w ok i := by
    simp only [bin_square F w ok, sum_add_distrib, mul_add, hG]
  have h1' : B^2 - 2 * B * d + V ≤
      N * (∑ i ∈ S, (mass F w i)^2) + 2 * U * ∑ i ∈ S, r i := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h1]
  have h2' : N * (∑ i ∈ S, (mass F w i)^2) ≤ U^2 - 2 * U * d + V := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h2]
  refine ⟨by linarith only [h1', hs, hbad], by linarith only [h2', hs, h3], ?_, ?_⟩
  · rw [hd, hV, hn]
    exact bin_cauchy S b
  · rw [hd, hV, mul_sum, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcap i hi) (hb i hi)

/-- A fixed gap below B² would force a nonzero prime column
once the two losses vanish. -/
theorem prime_lower {B U d V R G ε η : ℝ} (hB : 0 < B) (hv : d^2 ≤ V)
    (hl : B^2 - 2 * B * d + V - 2 * U * R - ε ≤ G)
    (hg : G ≤ B^2 - η) :
    (η - 2 * U * R - ε) / (2 * B) ≤ d := by
  rw [div_le_iff₀ (by linarith : 0 < 2 * B)]
  linarith [sq_nonneg d]

/-- The numerical comparison for β = 0.3759, a = 1 / 160000, s = 16. -/
theorem small_gap {B U : ℝ} (hBU : B ≤ U)
    (hb : B ≤ 2 * ((1 - 0.3759) / (1 / 160000) + 1))
    (hg : U - B ≤ 4 / (0.376 * (Nat.factorial 16 : ℝ))) :
    (0.376 - (0.3759 : ℝ)) / (1 / 160000) = 16 ∧
    U^2 - B^2 < 1 / 1000000 := by
  have hc : U - B ≤ (4 : ℝ) / (0.376 * 20922789888000) := by
    norm_num [Nat.factorial] at hg ⊢
    exact hg
  have hk : U + B ≤ 2 * 199714 + (4 : ℝ) / (0.376 * 20922789888000) := by
    linarith
  constructor
  · norm_num
  · have he := mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hBU)
    have hf := mul_le_mul_of_nonneg_right hc
      (by norm_num : (0 : ℝ) ≤ 2 * 199714 + 4 / (0.376 * 20922789888000))
    linarith only [he, hf]

end
end GrossCrossings.Directional.CrossRowMass
