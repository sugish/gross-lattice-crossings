import Spectrum
import Central24
import PrimeTransfer

/-!
# The remaining analytic input, in unscaled character form
A fixed-modulus version of Bhowmik--Halupczok--Matsumoto--Suzuki,
arXiv:1704.06103, Lemma 4. The bounded character constant and a possible
endpoint contribution of size at most log x are absorbed by the error.
-/
noncomputable section
namespace ExplicitInput
open GrossTail24 DirichletCharacter ArithmeticFunction Multiplicity24
open Classical

def twist (χ : Char24) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range ⌈x⌉₊, χ (n : ZMod 24) * (vonMangoldt n : ℂ)

def pole (χ : Char24) (x : ℝ) : ℂ := if χ = 1 then (x : ℂ) else 0

def zeros (χ : Char24) (T : ℝ) : Finset ℂ :=
  (Twist17.cuts ⌈T⌉₊).filter fun z => |z.im| ≤ T ∧ LFunction χ z = 0

def term (χ : Char24) (x : ℝ) (z : ℂ) : ℂ :=
  (analyticOrderNatAt (entireL χ) z : ℂ) * Complex.exp (z * (Real.log x : ℂ)) / z

def zsum (χ : Char24) (x T : ℝ) : ℂ := ∑ z ∈ zeros χ T, term χ x z

def err (χ : Char24) (x T : ℝ) : ℂ := twist χ x - pole χ x + zsum χ x T

def bound (x T : ℝ) := 1 + Real.log x + (x/T) * Real.log (24*x*T)^2

/-- The classical truncated explicit formula. No assumptions on uniformity in q. -/
def Lemma4 : Prop := ∀ χ : Char24, ∃ C : ℝ, 0 ≤ C ∧ ∀ x T : ℝ,
    2 ≤ x → 2 ≤ T → ‖err χ x T‖ ≤ C * bound x T

def ave (a : ℕ) (f : Char24 → ℂ) : ℂ :=
  (8:ℂ)⁻¹ * ∑ χ : Char24, χ (a : ZMod 24)⁻¹ * f χ

end ExplicitInput
end
