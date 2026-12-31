import GrossCrossings.Directional.LensSphere31

/-! Truncated convolution of the conjugate first vector and the second vector. -/

noncomputable section

namespace GrossCrossings.Directional.LensResidualVector38

open LensSphere31
open scoped ComplexConjugate

variable {p q : ℕ} [NeZero p]

/-- Restricting both indices to the coordinate range implements zero extension. -/
def coeff (x y : S q) (l : ℕ) : ℂ :=
  ∑ ij ∈ Finset.univ.filter (fun ij : Fin q × Fin q => ij.1.val + ij.2.val = l),
    conj (x.val ij.1) * y.val ij.2

/-- Retain the coefficients of degrees strictly below `r`. -/
def v (r : ℕ) (z : S q × S q) : E r :=
  WithLp.toLp 2 (fun i : Fin r => coeff z.1 z.2 i.val)

theorem v_apply (r : ℕ) (x y : S q) (i : Fin r) :
    v r (x, y) i = coeff x y i.val := rfl

theorem continuous_coeff (q l : ℕ) :
    Continuous (fun z : S q × S q => coeff z.1 z.2 l) := by
  unfold coeff
  apply continuous_finsetSum
  intro ij _
  have hc (i : Fin q) : Continuous (fun x : S q => x.val i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin q => ℂ) i).comp continuous_subtype_val
  exact ((hc ij.1).comp continuous_fst).star.mul ((hc ij.2).comp continuous_snd)

theorem continuous_v (q r : ℕ) : Continuous (v (q := q) r) := by
  have h : Continuous (fun z : S q × S q => fun i : Fin r => coeff z.1 z.2 i.val) :=
    continuous_pi fun i => continuous_coeff q i.val
  exact (PiLp.continuous_toLp 2 (fun _ : Fin r => ℂ)).comp h

theorem equiv (r : ℕ) (a b : C p) (x y : S q) :
    v r (a • x, b • y) = ((a⁻¹ * b).val : ℂ) • v r (x, y) := by
  apply PiLp.ext
  intro i
  change coeff (a • x) (b • y) i.val = ((a⁻¹ * b).val : ℂ) * coeff x y i.val
  unfold coeff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  rw [smul_val, smul_val, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul, map_mul, Complex.conj_rootsOfUnity a.property, mul_mul_mul_comm]
  rfl

private theorem earliest (x : S q) :
    ∃ i : Fin q, x.val i ≠ 0 ∧ ∀ j : Fin q, x.val j ≠ 0 → i.val ≤ j.val := by
  classical
  let s := Finset.univ.filter (fun i : Fin q => x.val i ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    apply ne_zero_of_mem_unit_sphere x
    apply PiLp.ext
    intro i
    by_contra hi
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨s.min' hs, (Finset.mem_filter.mp (s.min'_mem hs)).2, ?_⟩
  intro j hj
  exact s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

/-- The index of the first nonzero coordinate, starting at zero. -/
def first (x : S q) : ℕ := (earliest x).choose.val

theorem first_lt (x : S q) : first x < q := (earliest x).choose.isLt

theorem first_ne_zero (x : S q) : x.val ⟨first x, first_lt x⟩ ≠ 0 :=
  (earliest x).choose_spec.1

theorem le_first_iff (x : S q) (i : ℕ) :
    i ≤ first x ↔ ∀ a : Fin q, a.val < i → x.val a = 0 := by
  constructor
  · intro hi a ha
    by_contra hn
    exact ha.not_ge (hi.trans ((earliest x).choose_spec.2 a hn))
  · intro h
    by_contra! hi
    exact first_ne_zero x (h ⟨first x, first_lt x⟩ hi)

private theorem term_bounds (x y : S q) (ij : Fin q × Fin q)
    (h : conj (x.val ij.1) * y.val ij.2 ≠ 0) :
    first x ≤ ij.1.val ∧ first y ≤ ij.2.val := by
  have hn : x.val ij.1 ≠ 0 ∧ y.val ij.2 ≠ 0 := by simpa [not_or] using h
  exact ⟨(earliest x).choose_spec.2 _ hn.1, (earliest y).choose_spec.2 _ hn.2⟩

theorem coeff_eq_zero_of_lt (x y : S q) {l : ℕ} (hl : l < first x + first y) :
    coeff x y l = 0 := by
  apply Finset.sum_eq_zero
  intro ij hij
  by_contra hn
  obtain ⟨hx, hy⟩ := term_bounds x y ij hn
  have he : ij.1.val + ij.2.val = l := (Finset.mem_filter.mp hij).2
  omega

/-- Only the two first nonzero coordinates contribute at this degree. -/
theorem coeff_first_ne_zero (x y : S q) : coeff x y (first x + first y) ≠ 0 := by
  let i : Fin q := ⟨first x, first_lt x⟩
  let j : Fin q := ⟨first y, first_lt y⟩
  have hij : (i, j) ∈ Finset.univ.filter
      (fun k : Fin q × Fin q => k.1.val + k.2.val = first x + first y) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  unfold coeff
  rw [Finset.sum_eq_single_of_mem (i, j) hij]
  · have hx : conj (x.val i) ≠ 0 := by simpa [i] using first_ne_zero x
    exact mul_ne_zero hx (first_ne_zero y)
  · intro k hk hne
    by_contra hn
    obtain ⟨hx, hy⟩ := term_bounds x y k hn
    have he : k.1.val + k.2.val = first x + first y := (Finset.mem_filter.mp hk).2
    have hi : k.1 = i := Fin.ext (show k.1.val = first x by omega)
    have hj : k.2 = j := Fin.ext (show k.2.val = first y by omega)
    exact hne (Prod.ext hi hj)

theorem v_eq_zero_iff (r : ℕ) (x y : S q) :
    v r (x, y) = 0 ↔ r ≤ first x + first y := by
  constructor
  · intro h
    by_contra! hr
    exact coeff_first_ne_zero x y (congrArg (fun w : E r => w ⟨first x + first y, hr⟩) h)
  · intro hr
    apply PiLp.ext
    intro i
    exact coeff_eq_zero_of_lt x y (i.isLt.trans_le hr)

#print axioms continuous_v
#print axioms equiv
#print axioms le_first_iff
#print axioms v_eq_zero_iff

end GrossCrossings.Directional.LensResidualVector38
