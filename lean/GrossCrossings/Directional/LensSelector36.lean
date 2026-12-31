import GrossCrossings.Directional.LensData31
import GrossCrossings.Directional.LensShort31
import Mathlib.Topology.UrysohnsLemma

namespace GrossCrossings.Directional.LensSelector36

open LensSphere31 LensData31

variable {p q k : ℕ} [NeZero p]

private theorem outside {U : Set (S q × S q)}
    (hi : ∀ (a b : C p) x y, (x, y) ∈ U → (a • x, b • y) ∈ U)
    {z : S q × S q} (hz : z ∉ U) (g : C p × C p) :
    (g.1 • z.1, g.2 • z.2) ∉ U := by
  intro h
  apply hz
  simpa only [inv_smul_smul, Prod.mk.eta] using hi g.1⁻¹ g.2⁻¹ _ _ h

/-- The product of the translates of a separating function is invariant.
Its endpoint values are preserved even when one complement is empty. -/
theorem selector (A B : Set (S q × S q)) (hA : IsOpen A) (hB : IsOpen B)
    (ia : ∀ (a b : C p) x y, (x, y) ∈ A → (a • x, b • y) ∈ A)
    (ib : ∀ (a b : C p) x y, (x, y) ∈ B → (a • x, b • y) ∈ B)
    (cov : ∀ z, z ∈ A ∨ z ∈ B) :
    ∃ r : S q × S q → unitInterval, Continuous r ∧
      (∀ (a b : C p) x y, r (a • x, b • y) = r (x, y)) ∧
      (∀ z, z ∉ B → r z = 0) ∧ ∀ z, z ∉ A → r z = 1 := by
  classical
  let := Fintype.ofFinite (C p × C p)
  have hd : Disjoint Bᶜ Aᶜ := Set.disjoint_left.mpr fun z hb ha => (cov z).elim ha hb
  obtain ⟨f, h0, h1, hf⟩ :=
    exists_continuous_zero_one_of_isClosed hB.isClosed_compl hA.isClosed_compl hd
  let F (g : C p × C p) (z : S q × S q) := f (g.1 • z.1, g.2 • z.2)
  let R (z : S q × S q) := ∏ g : C p × C p, F g z
  have hR : Continuous R := by
    apply continuous_finsetProd
    intro g _
    exact f.continuous.comp ((continuous_fst.const_smul g.1).prodMk
      (continuous_snd.const_smul g.2))
  have hI (z : S q × S q) : R z ∈ unitInterval :=
    ⟨Finset.prod_nonneg (fun _ _ => (hf _).1),
      Finset.prod_le_one (fun _ _ => (hf _).1) (fun _ _ => (hf _).2)⟩
  refine ⟨fun z => ⟨R z, hI z⟩, hR.subtype_mk _, ?_, ?_, ?_⟩
  · intro a b x y
    apply Subtype.ext
    change R (a • x, b • y) = R (x, y)
    apply Fintype.prod_equiv (Equiv.mulRight (a, b))
    intro g
    change f (g.1 • a • x, g.2 • b • y) = f ((g.1 * a) • x, (g.2 * b) • y)
    rw [mul_smul, mul_smul]
  · intro z hz
    apply Subtype.ext
    change R z = 0
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : C p × C p))
    exact h0 (outside ib hz 1)
  · intro z hz
    apply Subtype.ext
    change R z = 1
    exact Finset.prod_eq_one fun g _ => h1 (outside ia hz g)

/-- A family safe at the respective endpoints and throughout the overlap
gives an equivariant map to the unit sphere. -/
theorem difference (V : (S q × S q) × unitInterval → E k) (hV : Continuous V)
    (he : ∀ (a b : C p) x y t,
      V ((a • x, b • y), t) = ((a⁻¹ * b).val : ℂ) • V ((x, y), t))
    (A B : Set (S q × S q)) (hA : IsOpen A) (hB : IsOpen B)
    (ia : ∀ (a b : C p) x y, (x, y) ∈ A → (a • x, b • y) ∈ A)
    (ib : ∀ (a b : C p) x y, (x, y) ∈ B → (a • x, b • y) ∈ B)
    (cov : ∀ z, z ∈ A ∨ z ∈ B)
    (h0 : ∀ z ∈ A, V (z, 0) ≠ 0) (h1 : ∀ z ∈ B, V (z, 1) ≠ 0)
    (h01 : ∀ z ∈ A ∩ B, ∀ t, V (z, t) ≠ 0) : Difference p q k := by
  obtain ⟨r, hr, hi, r0, r1⟩ := selector A B hA hB ia ib cov
  let D (z : S q × S q) := V (z, r z)
  have hD : Continuous D := hV.comp (continuous_id.prodMk hr)
  have hn (z : S q × S q) : D z ≠ 0 := by
    by_cases ha : z ∈ A
    · by_cases hb : z ∈ B
      · exact h01 z ⟨ha, hb⟩ (r z)
      · exact (show V (z, r z) ≠ 0 by rw [r0 z hb]; exact h0 z ha)
    · exact (show V (z, r z) ≠ 0 by rw [r1 z ha]; exact h1 z ((cov z).resolve_left ha))
  refine ⟨fun z => LensShort31.toSphere (D z) (hn z),
    LensShort31.continuous_toSphere hD hn, ?_⟩
  intro a b x y
  apply Subtype.ext
  rw [LensShort31.toSphere_val, smul_val, LensShort31.toSphere_val]
  unfold D NormedSpace.normalize
  rw [hi, he, norm_smul, norm_scalar, one_mul, smul_comm]

#print axioms selector
#print axioms difference

end GrossCrossings.Directional.LensSelector36
