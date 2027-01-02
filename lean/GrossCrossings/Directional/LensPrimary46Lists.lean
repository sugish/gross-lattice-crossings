import GrossCrossings.Directional.LensPrimary46Layer
import GrossCrossings.Directional.LensFactor45

/-! # Product sections, their zero strata and the lower-skeleton radius

Only n entries per list are used. General position is a condition on
each individual factor, also for the empty selection at vertices.
-/

noncomputable section

namespace GrossCrossings.Directional.LensPrimary46

open LensSphere31 LensProductDomain43 LensJoinDim41 LensJoinAction41
open LensPrimarySwap43 LensMixed44 LensBased44 LensFactor45

structure ListData (p N n : ℕ) [Fintype (C p)] (side : Bool) where
  val : J p N → Fin n → ℂ
  cont : Continuous val
  equiv : ∀ g x i, val (act g x) i = ((χ side g).val : ℂ) * val x i
  bound : ∀ (I : Finset (Fin n)) x, (∀ i ∈ I, val x i = 0) → 2*I.card ≤ dim x.val
  finite : ∀ (I : Finset (Fin n)),
    {x : J p N | dim x.val ≤ 2*I.card ∧ ∀ i ∈ I, val x i = 0}.Finite

variable {p N n k s : ℕ} [Fintype (C p)]

def weight (s : ℕ) (x : B p N k) : ℝ :=
  ∑ i ∈ Finset.range (s+2), radius i x.val.1 * radius (s+1-i) x.val.2

theorem continuous_weight (s : ℕ) : Continuous (weight (p := p) (N := N) (k := k) s) :=
  continuous_finsetSum _ fun i _ =>
    ((continuous_radius i).comp continuous_subtype_val.fst).mul
      ((continuous_radius _).comp continuous_subtype_val.snd)

theorem weight_nonneg (s : ℕ) (x : B p N k) : 0 ≤ weight s x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (radius_nonneg _ _) (radius_nonneg _ _)

theorem weight_zero (s : ℕ) (x : B p N k) : weight s x = 0 ↔ x ∈ lower p N k s := by
  change _ ↔ dim x.val.1.val + dim x.val.2.val ≤ s
  constructor
  · intro h
    by_contra! hx
    let i := min (dim x.val.1.val) (s+1)
    have hi : i ∈ Finset.range (s+2) := Finset.mem_range.mpr (by unfold i; omega)
    have h₁ : 0 < radius i x.val.1 :=
      lt_of_le_of_ne (radius_nonneg _ _) (Ne.symm fun he =>
        (not_lt_of_ge (min_le_left _ _)) ((radius_zero _ _).mp he))
    have h₂ : 0 < radius (s+1-i) x.val.2 :=
      lt_of_le_of_ne (radius_nonneg _ _) (Ne.symm fun he => by
        have := (radius_zero _ _).mp he
        unfold i at this
        omega)
    exact (lt_of_lt_of_le (mul_pos h₁ h₂) (Finset.single_le_sum
      (f := fun j => radius j x.val.1 * radius (s+1-j) x.val.2)
      (fun _ _ => mul_nonneg (radius_nonneg _ _) (radius_nonneg _ _)) hi)).ne' h
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    rw [mul_eq_zero,radius_zero,radius_zero]
    omega

theorem weight_left (s : ℕ) (g : C p) (x : B p N k) : weight s (g • x) = weight s x := by
  simp only [weight,LensProductDomain43.smul_val,radius_act]

theorem weight_right (s : ℕ) (g : C p) (x : B p N k) : weight s (right g x) = weight s x := by
  simp only [weight,right_val,radius_act]

variable (a : ListData p N n true) (b : ListData p N n false)

def product (x : B p N k) (j : Fin n) : ℂ := a.val x.val.1 j * b.val x.val.2 j

def stratum (I : Finset (Fin n)) (x : B p N k) : Prop :=
  (∀ i ∈ I, a.val x.val.1 i = 0) ∧ (∀ i ∉ I, b.val x.val.2 i = 0)

def select (A : Finset (Fin n)) (x : B p N k) (i j : Fin n) : ℂ :=
  if i ∈ A then a.val x.val.1 j else b.val x.val.2 j

def complement (A : Finset (Fin n)) (f : Fin n → Fin n) (x : B p N k) (i : Fin n) : ℂ :=
  if i ∈ A then b.val x.val.2 (f i) else a.val x.val.1 (f i)

theorem continuous_product : Continuous (product (k := k) a b) :=
  (a.cont.comp continuous_subtype_val.fst).mul (b.cont.comp continuous_subtype_val.snd)

theorem continuous_select (A : Finset (Fin n)) (i j) : Continuous fun x : B p N k =>
    select a b A x i j := by
  by_cases h : i ∈ A
  · simp only [select,if_pos h]
    exact (continuous_apply j).comp (a.cont.comp continuous_subtype_val.fst)
  simp only [select,if_neg h]
  exact (continuous_apply j).comp (b.cont.comp continuous_subtype_val.snd)

theorem continuous_complement (A : Finset (Fin n)) (f : Fin n → Fin n) :
    Continuous (complement (k := k) a b A f) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ A
  · simp only [complement,if_pos h]
    exact (continuous_apply _).comp (b.cont.comp continuous_subtype_val.snd)
  simp only [complement,if_neg h]
  exact (continuous_apply _).comp (a.cont.comp continuous_subtype_val.fst)

theorem product_eq (A : Finset (Fin n)) (f : Fin n → Fin n) (x : B p N k) (i : Fin n) :
    product a b x (f i) = complement a b A f x i * select a b A x i (f i) := by
  by_cases h : i ∈ A <;> simp [product,complement,select,h,mul_comm]

theorem product_zero (x : B p N k) :
    product a b x = 0 ↔ ∃ I, stratum a b I x := by
  constructor
  · intro h
    refine ⟨Finset.univ.filter fun i => a.val x.val.1 i = 0,?_,?_⟩
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    intro i hi
    have he : a.val x.val.1 i * b.val x.val.2 i = 0 := congrFun h i
    exact (mul_eq_zero.mp he).resolve_left fun ha => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)
  · rintro ⟨I,h₁,h₂⟩
    funext i
    exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr fun hi => h₂ _ (fun h => hi (h₁ i h)))

theorem stratum_bound {I : Finset (Fin n)} {x : B p N k} (h : stratum a b I x) :
    2*I.card ≤ dim x.val.1.val ∧ 2*Iᶜ.card ≤ dim x.val.2.val :=
  ⟨a.bound I _ h.1,b.bound Iᶜ _ (fun i hi => h.2 i (Finset.mem_compl.mp hi))⟩

theorem nonzero_low (x : B p N k) (hx : dim x.val.1.val + dim x.val.2.val < 2*n) :
    product a b x ≠ 0 := by
  intro h
  obtain ⟨I,hI⟩ := (product_zero a b x).mp h
  obtain ⟨h₁,h₂⟩ := stratum_bound a b hI
  rw [Finset.card_compl,Fintype.card_fin] at h₂
  omega

theorem stratum_finite (I : Finset (Fin n)) :
    {x : B p N (2*n) | stratum a b I x}.Finite := by
  refine (((a.finite I).prod (b.finite Iᶜ)).preimage (f := Subtype.val)
    Subtype.val_injective.injOn).subset ?_
  intro x hx
  obtain ⟨h₁,h₂⟩ := stratum_bound a b hx
  have h := x.property
  refine ⟨⟨?_,hx.1⟩,⟨?_,fun i hi => hx.2 i (Finset.mem_compl.mp hi)⟩⟩ <;>
    rw [Finset.card_compl,Fintype.card_fin] at * <;> omega

theorem product_finite : {x : B p N (2*n) | product a b x = 0}.Finite := by
  refine (Set.finite_iUnion (fun I => stratum_finite a b I)).subset ?_
  intro x hx
  exact Set.mem_iUnion.mpr ((product_zero a b x).mp hx)

#print axioms weight_zero
#print axioms nonzero_low
#print axioms product_finite

end GrossCrossings.Directional.LensPrimary46
