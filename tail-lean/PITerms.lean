import PIBase
import AlignZeros
import Endpoint24

noncomputable section
namespace FromPI
open GrossTail24 DirichletCharacter ExplicitInput
open scoped Classical

def base (χ : Char24) (x : ℝ) : ℂ := PI.psi0 χ.primitiveCharacter x

def psum (χ : Char24) (x T : ℝ) : ℂ :=
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  ∑ᶠ z ∈ PI.ZerosBelow χ.primitiveCharacter T,
    (analyticOrderNatAt (LFunction χ.primitiveCharacter) z : ℂ) * ((x : ℂ) ^ z / z)

def strict (χ : Char24) (x T : ℝ) : ℂ :=
  ∑ z ∈ (zeros χ T).filter (fun z => |z.im| < T), term χ x z

def negligible (e : ℝ → ℝ → ℂ) (d : ℕ) : Prop :=
  Filter.Tendsto (fun u : ℝ => (Real.exp (-u/2) : ℂ) * e ((d:ℝ)*Real.exp u) (Real.exp u))
    Filter.atTop (nhds 0)

end FromPI
end
