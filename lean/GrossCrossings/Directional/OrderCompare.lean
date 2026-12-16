import GrossCrossings.Directional.GrossFixedAlgebra
import GrossCrossings.Directional.OrderFullBasis
import GrossCrossings.Directional.OrderConnector
import GrossCrossings.Directional.OrderScaledGram
import GrossCrossings.Directional.OrderGamma

/-! Maximal orders in a fixed rational Hamilton algebra. -/

namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderGram OrderSubring
noncomputable section

/-- Maximal among all subrings of A finitely generated over the integers.
The rational spanning condition is part of being an order. -/
def MaximalIn (A : Subalgebra ℚ H) (T : Subring H) : Prop :=
  Module.Finite ℤ T ∧ Algebra.adjoin ℚ (T : Set H) = A ∧
  ∀ U : Subring H, Module.Finite ℤ U → T ≤ U → U ≤ A.toSubring → T = U

variable {p : ℕ} {S T : Subring H} {A : Subalgebra ℚ H}

theorem trace_maximal (hp : p.Prime) (O : TraceBasis p S) :
    MaximalIn (Algebra.adjoin ℚ (S : Set H)) S := by
  refine ⟨Module.Finite.of_basis O.basis,rfl,?_⟩
  intro U hU h hA
  exact maximal_in_adjoin hp O h hA

private theorem star_mem_order (O : TraceBasis p S) {x : H} (hx : x ∈ S) : star x ∈ S := by
  have hg : gross x ∈ lattice S := (lattice_mem S _).mpr ⟨x,hx,rfl⟩
  have hi : gross x ∈ S := lattice_in_order O hg
  simpa [gross] using S.sub_mem hx hi

private theorem scale_integer {r : ℚ} {m : ℤ} {x : H}
    (hm : (m : ℝ) = (r : ℝ)*Quaternion.normSq x) :
    (m : H) = ((r : ℝ) : H) * (↑(Quaternion.normSq x) : H) := by
  rw [← Quaternion.coe_mul, ← hm, Quaternion.coe_intCast]

private theorem from_multiples {ι : Type*} {m : ι → ℤ} {U : Subring H} {z : H}
    (hg : ∀ d : ℤ, (∀ x : ι, d ∣ m x) → d ∣ 1)
    (hm : ∀ x : ι, (m x : H)*z ∈ U) : z ∈ U := by
  let f : ℤ →+ H :=
    { toFun := fun n => (n:H)*z
      map_zero' := by simp
      map_add' := fun a b => by simp [add_mul] }
  have h : (1:ℤ) ∈ U.toAddSubgroup.comap f := one_of_gcd hg _ hm
  change ((1:ℤ) : H) * z ∈ U at h
  simpa using h

/-- Any maximal order in a span with one prime-discriminant model
has a trace basis with this same discriminant. -/
theorem trace_of_maximal (hp : p.Prime) (O : TraceBasis p S)
    (ht : MaximalIn (Algebra.adjoin ℚ (S : Set H)) T) : Nonempty (TraceBasis p T) := by
  obtain ⟨hTf,hspan,hmax⟩ := ht
  let A := Algebra.adjoin ℚ (S : Set H)
  have htA : (T : Set H) ⊆ A := by
    rw [show A = Algebra.adjoin ℚ (T : Set H) from hspan.symm]
    exact Algebra.subset_adjoin
  obtain ⟨b,D,hb,hD,hd⟩ := full_basis (T := T) hp.pos O hspan.symm
  obtain ⟨I,r,m,hI,hS,hl,hr,hm,hg⟩ := connector hp.pos O b htA
  have hA : ∀ x : I, x.val ∈ A := fun x => Algebra.subset_adjoin (hS x)
  have hstar : ∀ x : I, star x.val ∈ A := fun x =>
    Algebra.subset_adjoin (star_mem_order O (hS x))
  obtain ⟨U,V,hU,hV,hUA,hVA,hu,hv⟩ := gamma_orders I r m hm hA hstar
  have hsu : S ≤ U := by
    intro s hs
    refine from_multiples hg fun x => ?_
    have h := hu ⟨s*x.val,hl s hs x⟩ x
    change ((r:ℝ):H) * (s * x.val) * star x.val ∈ U at h
    rw [scale_integer (hm x), mul_assoc, Quaternion.coe_commutes _ s]
    simpa only [mul_assoc, Quaternion.self_mul_star] using h
  have htv : T ≤ V := by
    intro t ht
    refine from_multiples hg fun x => ?_
    have h := hv x ⟨x.val*t,hr t ht x⟩
    change ((r:ℝ):H) * star x.val * (x.val*t) ∈ V at h
    rw [scale_integer (hm x)]
    rwa [mul_assoc, ← mul_assoc (star x.val), Quaternion.star_mul_self, ← mul_assoc] at h
  have hUS : S = U := maximal_in_adjoin hp O hsu hUA
  have hVT : T = V := hmax V hV htv hVA
  subst U
  subst V
  refine ⟨⟨b,hb,D,hD,?_⟩⟩
  apply scaled_discriminant hp.pos O b D hD hd I r m hm hg
  · exact fun x s hs => hv x ⟨s*x.val,hl s hs x⟩
  · exact fun x t ht => hu ⟨x.val*t,hr t ht x⟩ x

end
end GrossCrossings.Directional.GrossBridge
