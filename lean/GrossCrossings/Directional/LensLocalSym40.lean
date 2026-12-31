import GrossCrossings.Directional.LensLocalPath40
import GrossCrossings.Directional.LensLocalFold40
import GrossCrossings.Directional.LensPermute40

/-!
# Connecting local products up to a permutation of slots

A path can arrive at a representative whose factors are ordered differently.
The simultaneous permutation of local dimensions and inputs acts on the
product by an ordinary coordinate permutation of its complex vector part.
-/

noncomputable section

namespace GrossCrossings.Directional.LensLocalSym40

open LensSphere31 LensPoleClass38 LensLocalSmash40 LensLocalPath40 LensFlatten40

variable {p q n t : ℕ} [NeZero p] {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}

/-- A local homotopy from `F` to the block permutation of `G` specified by `σ`. -/
structure Witness (F G : Sections p q (t * n) Z hs) (σ : Equiv.Perm (Fin t)) where
  m : ℕ
  d : Fin t → ℕ
  dim : Fin t → Z × unitInterval → ℕ
  f : Fin t → Z × unitInterval → E n × ℝ
  D : Conditions dim m f d
  hd : ∀ a b z s i, dim i (act hs a b z, s) = dim i (z, s)
  he : ∀ a b z s i, dim i (z, s) ≤ m → f i (act hs a b z, s) =
    (((a⁻¹ * b).val : ℂ) • (f i (z, s)).1, (f i (z, s)).2)
  start : ∀ z, prod dim m f (z, 0) = F.val z
  finish : ∀ z, prod dim m f (z, 1) = (perm n σ (G.val z).1, (G.val z).2)

/-- Existence of a local homotopy with an arbitrary final block order. -/
def Connected (F G : Sections p q (t * n) Z hs) : Prop :=
  ∃ σ : Equiv.Perm (Fin t), Nonempty (Witness F G σ)

section

variable {F G : Sections p q (t * n) Z hs} {σ : Equiv.Perm (Fin t)}

theorem Witness.connected (W : Witness F G σ) : Connected F G := ⟨σ, ⟨W⟩⟩

theorem Witness.eq (W : Witness F G σ) : ZerothHomotopy.mk F = ZerothHomotopy.mk G :=
  (LensLocalPath40.class_eq F (LensPermute40.permute (indexPerm n σ) G)
    W.D W.hd W.he W.start W.finish).trans (LensPermute40.class_eq _ G)

theorem Connected.eq (h : Connected F G) : ZerothHomotopy.mk F = ZerothHomotopy.mk G := by
  obtain ⟨_, ⟨W⟩⟩ := h
  exact W.eq

end

/-- Taking the local product commutes with restriction to any time slice. -/
theorem prod_time_slice {X : Type*} (dim : Fin t → X × unitInterval → ℕ)
    (m : ℕ) (f : Fin t → X × unitInterval → E n × ℝ) (s : unitInterval) (x : X) :
    prod dim m f (x, s) =
      prod (fun i z => dim i (z, s)) m (fun i z => f i (z, s)) x := by
  by_cases h : ∀ i, dim i (x, s) ≤ m
  · rw [prod_in dim m f _ h, prod_in (fun i z => dim i (z, s)) m _ x h]
  · rw [prod_out dim m f _ h, prod_out (fun i z => dim i (z, s)) m _ x h]

variable (F G : Sections p q (t * n) Z hs) (σ : Equiv.Perm (Fin t))
  {dim : Fin t → Z × unitInterval → ℕ} {m : ℕ}
  {f : Fin t → Z × unitInterval → E n × ℝ} {d : Fin t → ℕ}
  (D : Conditions dim m f d)
  (hd : ∀ a b z s i, dim i (act hs a b z, s) = dim i (z, s))
  (he : ∀ a b z s i, dim i (z, s) ≤ m → f i (act hs a b z, s) =
    (((a⁻¹ * b).val : ℂ) • (f i (z, s)).1, (f i (z, s)).2))
  (h₀ : ∀ z, prod dim m f (z, 0) = F.val z)
  (dimG : Fin t → Z → ℕ) (g : Fin t → Z → E n × ℝ)

/-- The terminal section and the cylinder may have different cutoffs when
the endpoint identity is given directly at the product level. -/
def of_permute {mG : ℕ} (hG : ∀ z, prod dimG mG g z = G.val z)
    (h₁ : ∀ z, prod dim m f (z, 1) = prod (dimG ∘ σ) mG (g ∘ σ) z) :
    Witness F G σ := by
  refine ⟨m, d, dim, f, D, hd, he, h₀, ?_⟩
  intro z
  simp only [h₁, LensLocalFold40.permute, hG]

include D hd he h₀ in
theorem class_eq_of_permute {mG : ℕ} (hG : ∀ z, prod dimG mG g z = G.val z)
    (h₁ : ∀ z, prod dim m f (z, 1) = prod (dimG ∘ σ) mG (g ∘ σ) z) :
    ZerothHomotopy.mk F = ZerothHomotopy.mk G :=
  (of_permute F G σ D hd he h₀ dimG g hG h₁).eq

variable (hG : ∀ z, prod dimG m g z = G.val z)
  (hdim : ∀ i z, dim i (z, 1) = dimG (σ i) z)
  (hval : ∀ i z, dim i (z, 1) ≤ m → f i (z, 1) = g (σ i) z)

/-- At time one only the input values on their individual sublevels matter. -/
def of_local : Witness F G σ := by
  refine ⟨m, d, dim, f, D, hd, he, h₀, ?_⟩
  have hp := LensLocalFold40.permute_of_eq dimG m g (fun i z => f i (z, 1))
    σ (fun i z => dim i (z, 1)) hdim hval
  intro z
  rw [prod_time_slice, hp]
  simp only [hG]

include D hd he h₀ hG hdim hval in
theorem class_eq_of_local : ZerothHomotopy.mk F = ZerothHomotopy.mk G :=
  (of_local F G σ D hd he h₀ dimG g hG hdim hval).eq

#print axioms Witness.eq
#print axioms Connected.eq
#print axioms class_eq_of_permute
#print axioms class_eq_of_local

end GrossCrossings.Directional.LensLocalSym40
