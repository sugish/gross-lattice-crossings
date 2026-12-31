import GrossCrossings.Directional.LensData31
import GrossCrossings.Directional.LensShort31
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Explicit sections for the pure blocks

Regroup the coordinates of a unit vector in complex dimension `q = P * Q`.
The two pullbacks to the product of spheres have characters `a⁻¹` and `b`.
Their tensor uses all pairs of coordinates and has character `a⁻¹ * b`.
These are geometric constructions on the covering spheres.
-/

noncomputable section
namespace GrossCrossings.Directional.LensPure36

open LensSphere31
open scoped ComplexConjugate

variable {p q P Q : ℕ}

abbrev Blocks (P Q : ℕ) := Fin Q → E P

/-- Reindex a coordinate by its block and its position within that block. -/
def index (hq : q = P * Q) : (Fin Q × Fin P) ≃ Fin q :=
  finProdFinEquiv.trans (finCongr ((Nat.mul_comm Q P).trans hq.symm))

def blocks (hq : q = P * Q) (x : S q) : Blocks P Q :=
  fun i => WithLp.toLp 2 (fun j => (x : E q) (index hq (i, j)))

theorem blocks_apply (hq : q = P * Q) (x : S q) (i : Fin Q) (j : Fin P) :
    blocks hq x i j = (x : E q) (index hq (i, j)) := rfl

private theorem continuous_E {X : Type*} [TopologicalSpace X] {f : X → E q}
    (hf : ∀ i, Continuous (fun x => f x i)) : Continuous f := by
  have hc : Continuous (fun x => WithLp.ofLp (f x)) := continuous_pi hf
  exact (PiLp.continuous_toLp 2 (fun _ : Fin q => ℂ)).comp hc

private theorem continuous_coord (hq : q = P * Q) (i : Fin Q) (j : Fin P) :
    Continuous (fun x => blocks hq x i j) :=
  (PiLp.continuous_apply 2 (fun _ : Fin q => ℂ) (index hq (i, j))).comp
    continuous_subtype_val

theorem continuous_blocks (hq : q = P * Q) : Continuous (blocks hq) :=
  continuous_pi fun i => continuous_E (continuous_coord hq i)

theorem exists_coord (hq : q = P * Q) (x : S q) :
    ∃ i j, blocks hq x i j ≠ 0 := by
  by_contra! h
  apply ne_zero_of_mem_unit_sphere x
  apply PiLp.ext
  intro r
  obtain ⟨⟨i, j⟩, rfl⟩ := (index hq).surjective r
  exact h i j

theorem blocks_ne_zero (hq : q = P * Q) (x : S q) : blocks hq x ≠ 0 := by
  obtain ⟨i, j, hij⟩ := exists_coord hq x
  exact fun h => hij (congrArg (fun v : Blocks P Q => v i j) h)

theorem blocks_smul [NeZero p] (hq : q = P * Q) (a : C p) (x : S q) :
    blocks hq (a • x) = (a.val : ℂ) • blocks hq x := by
  funext i
  apply PiLp.ext
  intro j
  rfl

/-- A continuous nowhere-zero vector with a specified transformation law. -/
def Section [NeZero p] {V : Type*} [TopologicalSpace V] [Zero V] [SMul ℂ V]
    (χ : C p → C p → C p) (F : S q × S q → V) : Prop :=
  Continuous F ∧ (∀ z, F z ≠ 0) ∧
    ∀ (a b : C p) x y, F (a • x, b • y) = ((χ a b).val : ℂ) • F (x, y)

def first (hq : q = P * Q) (z : S q × S q) : Blocks P Q :=
  fun i => WithLp.toLp 2 (fun j => conj (blocks hq z.1 i j))

def second (hq : q = P * Q) (z : S q × S q) : Blocks P Q := blocks hq z.2

theorem first_section (p : ℕ) [NeZero p] (hq : q = P * Q) :
    Section (fun a _ : C p => a⁻¹) (first hq) := by
  refine ⟨?_, ?_, ?_⟩
  · apply continuous_pi
    intro i
    apply continuous_E
    intro j
    exact ((continuous_coord hq i j).comp continuous_fst).star
  · intro z h
    obtain ⟨i, j, hij⟩ := exists_coord hq z.1
    have hz : conj (blocks hq z.1 i j) = 0 :=
      congrArg (fun v : Blocks P Q => v i j) h
    exact hij (by simpa using hz)
  · intro a b x y
    funext i
    apply PiLp.ext
    intro j
    change conj (blocks hq (a • x) i j) = ((a⁻¹).val : ℂ) * conj (blocks hq x i j)
    rw [blocks_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, map_mul,
      Complex.conj_rootsOfUnity a.property]
    rfl

theorem second_section (p : ℕ) [NeZero p] (hq : q = P * Q) :
    Section (fun _ b : C p => b) (second hq) :=
  ⟨(continuous_blocks hq).comp continuous_snd, fun z => blocks_ne_zero hq z.2,
    fun _ b _ y => blocks_smul hq b y⟩

section DirectSum

variable [NeZero p] {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]
    [Zero V] [Zero W] [SMulZeroClass ℂ V] [SMulZeroClass ℂ W]

/-- The two summands may carry different characters. -/
def SumSection (χ ψ : C p → C p → C p) (F : S q × S q → V × W) : Prop :=
  Continuous F ∧ (∀ z, F z ≠ 0) ∧
    ∀ (a b : C p) x y, F (a • x, b • y) =
      (((χ a b).val : ℂ) • (F (x, y)).1, ((ψ a b).val : ℂ) • (F (x, y)).2)

theorem Section.zero_right {χ : C p → C p → C p} {F : S q × S q → V}
    (hF : Section χ F) (ψ : C p → C p → C p) :
    SumSection χ ψ (fun z => (F z, (0 : W))) := by
  refine ⟨hF.1.prodMk continuous_const, fun z h => hF.2.1 z (congrArg Prod.fst h), ?_⟩
  intro a b x y
  exact Prod.ext (hF.2.2 a b x y) (smul_zero ((ψ a b).val : ℂ)).symm

theorem Section.zero_left {ψ : C p → C p → C p} {F : S q × S q → W}
    (hF : Section ψ F) (χ : C p → C p → C p) :
    SumSection χ ψ (fun z => ((0 : V), F z)) := by
  refine ⟨continuous_const.prodMk hF.1, fun z h => hF.2.1 z (congrArg Prod.snd h), ?_⟩
  intro a b x y
  exact Prod.ext (smul_zero ((χ a b).val : ℂ)).symm (hF.2.2 a b x y)

end DirectSum

/-- Retain both block indices and both positions within the blocks. -/
def pairIndex (hq : q = P * Q) :
    ((Fin Q × Fin P) × (Fin Q × Fin P)) ≃ Fin (q * q) :=
  (Equiv.prodCongr (index hq) (index hq)).trans finProdFinEquiv

def tensor (hq : q = P * Q) (z : S q × S q) : E (q * q) :=
  WithLp.toLp 2 fun t =>
    let ij := (pairIndex hq).symm t
    first hq z ij.1.1 ij.1.2 * second hq z ij.2.1 ij.2.2

theorem tensor_apply (hq : q = P * Q) (z : S q × S q) (i r : Fin Q) (j s : Fin P) :
    tensor hq z (pairIndex hq ((i, j), (r, s))) =
      first hq z i j * second hq z r s := by
  simp only [tensor, PiLp.toLp_apply, Equiv.symm_apply_apply]

theorem tensor_section (p : ℕ) [NeZero p] (hq : q = P * Q) :
    Section (fun a b : C p => a⁻¹ * b) (tensor hq) := by
  have hf := first_section p hq
  have hg := second_section p hq
  refine ⟨?_, ?_, ?_⟩
  · apply continuous_E
    intro t
    obtain ⟨⟨⟨i, j⟩, ⟨r, s⟩⟩, rfl⟩ := (pairIndex hq).surjective t
    simp only [tensor_apply]
    exact ((PiLp.continuous_apply 2 (fun _ : Fin P => ℂ) j).comp
      ((continuous_apply i).comp hf.1)).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin P => ℂ) s).comp
        ((continuous_apply r).comp hg.1))
  · intro z hz
    obtain ⟨i, j, hij⟩ := exists_coord hq z.1
    obtain ⟨r, s, hrs⟩ := exists_coord hq z.2
    have h₁ : first hq z i j ≠ 0 := by simpa [first] using hij
    have h₂ : second hq z r s ≠ 0 := hrs
    apply mul_ne_zero h₁ h₂
    rw [← tensor_apply, hz]
    rfl
  · intro a b x y
    apply PiLp.ext
    intro t
    obtain ⟨⟨⟨i, j⟩, ⟨r, s⟩⟩, rfl⟩ := (pairIndex hq).surjective t
    rw [PiLp.smul_apply, smul_eq_mul, tensor_apply, tensor_apply, hf.2.2, hg.2.2]
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    rw [mul_mul_mul_comm]
    rfl

/-- Normalize the full tensor. The target has complex dimension `q * q`. -/
theorem difference (p : ℕ) [NeZero p] (hq : q = P * Q) :
    LensData31.Difference p q (q * q) := by
  obtain ⟨hc, hn, he⟩ := tensor_section p hq
  refine ⟨fun z => LensShort31.toSphere (tensor hq z) (hn z),
    LensShort31.continuous_toSphere hc hn, ?_⟩
  intro a b x y
  apply Subtype.ext
  rw [LensShort31.toSphere_val, smul_val, LensShort31.toSphere_val, he]
  unfold NormedSpace.normalize
  rw [norm_smul, norm_scalar, one_mul, smul_comm]

#print axioms first_section
#print axioms second_section
#print axioms Section.zero_right
#print axioms Section.zero_left
#print axioms tensor_section
#print axioms difference

end GrossCrossings.Directional.LensPure36
