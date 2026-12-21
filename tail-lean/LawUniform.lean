import LawOrthogonal
import LawPrimitive
import LawPrimitiveChange
import LawPi
import LawUnweight

/-!
# Prime proportions at every fixed modulus

The cutoff in the explicit formula for a primitive character is the
fourth root of the real argument. We take the limit at a fixed modulus
before varying any of the cutoffs in the lattice question.
-/
noncomputable section
namespace LowerLaw
open Filter Topology
open scoped Classical

theorem all_characters {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    Tendsto (fun x : ℝ => PI.psi0 χ x / (x:ℂ)) atTop (𝓝 0) := by
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h := (primitive_change χ).add
    (primitive_limit χ.primitiveCharacter χ.primitiveCharacter_isPrimitive)
  simpa only [sub_add_cancel, zero_add] using h

theorem uniform (m : ℕ) [NeZero m] : APUniform m :=
  uniform_of_chars (fun χ => unweight χ (all_characters χ))
    (prime_pi (fun χ => unweight χ (all_characters χ)))

end LowerLaw
end
#print axioms LowerLaw.all_characters
#print axioms LowerLaw.uniform
