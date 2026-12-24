import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Determinant

/-!
# Counting ordered lattice bases up to signs and permutations

Real proportionality between two basis vectors in a common lattice
forces the scalar and its inverse to be integers. Thus an inclusion
of the two sets of unoriented directions gives a unique signed permutation.
The sign convention is that `true` keeps a vector unchanged.
-/

open Module

namespace GrossCrossings.Directional.WindowSigned

variable {ι M : Type*} [AddCommGroup M]

private theorem signed_injective (v : Basis ι ℤ M) (i j : ι) (s t : Bool)
    (h : (if s then v i else -v i) = (if t then v j else -v j)) :
    i = j ∧ s = t := by
  classical
  have hc := congrArg (fun x => v.repr x i) h
  have e : i = j := by
    by_contra hn
    cases s <;> cases t <;> simp [Ne.symm hn] at hc
  subst j
  exact ⟨rfl, by cases s <;> cases t <;> first | rfl | simp at hc⟩

/-- Construct all signed permutations inside the lattice, before
forgetting the integral structure. -/
noncomputable def permute (v : Basis ι ℤ M) (p : Equiv.Perm ι) (s : ι → Bool) :
    Basis ι ℤ M :=
  (v.reindex p.symm).unitsSMul (fun i => if s i then (1 : ℤˣ) else -1)

theorem permute_apply (v : Basis ι ℤ M) (p : Equiv.Perm ι) (s : ι → Bool) (i : ι) :
    permute v p s i = if s i then v (p i) else -v (p i) := by
  cases hs : s i <;> simp [permute, Basis.unitsSMul_apply, hs, Units.smul_def]

/-- Different pairs of permutation and signs give different bases. -/
theorem permute_injective (v : Basis ι ℤ M) :
    Function.Injective (fun u : Equiv.Perm ι × (ι → Bool) => permute v u.1 u.2) := by
  intro u r h
  have he (i : ι) : u.1 i = r.1 i ∧ u.2 i = r.2 i := by
    apply signed_injective v
    rw [← permute_apply, ← permute_apply]
    exact congrArg (fun b : Basis ι ℤ M => b i) h
  exact Prod.ext (Equiv.ext (fun i => (he i).1)) (funext (fun i => (he i).2))

/-- The determinant of a signed change of basis gives its orientation. -/
theorem det_permute [Fintype ι] [DecidableEq ι] (v : Basis ι ℤ M)
    (p : Equiv.Perm ι) (s : ι → Bool) :
    v.det (permute v p s) = (Equiv.Perm.sign p : ℤ) *
      ∏ i, if s i then (1 : ℤ) else -1 := by
  have he : ⇑(permute v p s) = fun i =>
      (if s i then (1 : ℤ) else -1) • (v ∘ p) i := by
    funext i
    rw [permute_apply]
    cases s i <;> simp
  rw [he, v.det.map_smul_univ (fun i => if s i then (1 : ℤ) else -1) (v ∘ p),
    AlternatingMap.map_perm,
    Basis.det_self, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_comm]
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- Integrality in both directions rules out any scalar except a sign. -/
theorem equal_or_neg (v w : Basis ι ℤ L) (i j : ι) {c : ℝ}
    (h : (w i : E) = c • (v j : E)) : w i = v j ∨ w i = -v j := by
  have hc : (v.repr (w i) j : ℝ) = c := by
    rw [← v.ofZLatticeBasis_repr_apply ℝ L, h, map_smul, Finsupp.smul_apply,
      ← v.ofZLatticeBasis_apply ℝ L, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  have hm : v.repr (w i) j * w.repr (v j) i = 1 := by
    have he : (v.repr (w i) j : ℝ) * (w.repr (v j) i : ℝ) = 1 := by
      rw [hc, ← w.ofZLatticeBasis_repr_apply ℝ L, ← smul_eq_mul,
        ← Finsupp.smul_apply, ← map_smul, ← h, ← w.ofZLatticeBasis_apply ℝ L,
        Basis.repr_self, Finsupp.single_eq_same]
    exact_mod_cast he
  rw [← hc] at h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hm with h1 | h1
  · exact Or.inl (Subtype.ext (by simpa [h1] using h))
  · exact Or.inr (Subtype.ext (by simpa [h1] using h))

/-- The hypothesis only asks for a real multiple for each new vector.
No matching of the two bases or choice of signs is supplied. -/
theorem existsUnique_signed [Finite ι] (v w : Basis ι ℤ L)
    (h : ∀ i, ∃ j, ∃ c : ℝ, (w i : E) = c • (v j : E)) :
    ∃! u : Equiv.Perm ι × (ι → Bool),
      ∀ i, w i = if u.2 i then v (u.1 i) else -v (u.1 i) := by
  have hp (i : ι) : ∃ j, ∃ s : Bool, w i = if s then v j else -v j := by
    obtain ⟨j, c, hc⟩ := h i
    rcases equal_or_neg v w i j hc with he | he
    · exact ⟨j, true, he⟩
    · exact ⟨j, false, he⟩
  choose f s hs using hp
  have hrev (i : ι) : (if s i then w i else -w i) = v (f i) := by
    rw [hs i]
    cases s i <;> simp
  have hinj : Function.Injective f := by
    intro i j he
    exact (signed_injective w i j (s i) (s j)
      ((hrev i).trans ((congrArg v he).trans (hrev j).symm))).1
  let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  refine ⟨(p, s), hs, ?_⟩
  intro u hu
  have he (i : ι) : u.1 i = p i ∧ u.2 i = s i :=
    signed_injective v _ _ _ _ ((hu i).symm.trans (hs i))
  exact Prod.ext (Equiv.ext (fun i => (he i).1)) (funext (fun i => (he i).2))

variable [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] in
/-- The same orientation in real coordinates. -/
theorem real_det_permute (e : Basis ι ℝ E) (v : Basis ι ℤ L) (p : Equiv.Perm ι)
    (s : ι → Bool) :
    e.det (fun i => (permute v p s i : E)) =
      (((Equiv.Perm.sign p : ℤ) : ℝ) * ∏ i, if s i then (1 : ℝ) else -1) *
        e.det (fun i => (v i : E)) := by
  let f := fun i => (v i : E)
  have he : (fun i => (permute v p s i : E)) = fun i =>
      (if s i then (1 : ℝ) else -1) • (f ∘ p) i := by
    funext i
    rw [permute_apply]
    cases s i <;> simp [f]
  rw [he, e.det.map_smul_univ (fun i => if s i then (1 : ℝ) else -1) (f ∘ p),
    AlternatingMap.map_perm, Units.smul_def, zsmul_eq_mul, smul_eq_mul,
    ← mul_assoc, mul_comm _ ((Equiv.Perm.sign p : ℤ) : ℝ)]

/-- Count bases with any prescribed real determinant once all short
lattice vectors lie on the given basis lines. -/
noncomputable def orderedEquiv (e : Basis ι ℝ E) (v : Basis ι ℤ L) (b t : ℝ)
    (hshort : ∀ i, ‖(v i : E)‖ ≤ b)
    (hlines : ∀ x : L, ‖(x : E)‖ ≤ b → ∃ j, ∃ c : ℝ, (x : E) = c • (v j : E)) :
    {u : Equiv.Perm ι × (ι → Bool) //
      (((Equiv.Perm.sign u.1 : ℤ) : ℝ) * ∏ i, if u.2 i then (1 : ℝ) else -1) *
        e.det (fun i => (v i : E)) = t} ≃
    {w : Basis ι ℤ L // (∀ i, ‖(w i : E)‖ ≤ b) ∧ e.det (fun i => (w i : E)) = t} := by
  refine Equiv.ofBijective (fun u => ⟨permute v u.val.1 u.val.2, ?_, ?_⟩) ?_
  · intro i
    rw [permute_apply]
    split <;> simpa using hshort (u.val.1 i)
  · rw [real_det_permute]
    exact u.property
  constructor
  · intro u r h
    exact Subtype.ext (permute_injective v (congrArg Subtype.val h))
  · rintro ⟨w, hw, hdet⟩
    obtain ⟨u, hu, _⟩ := existsUnique_signed v w (fun i => hlines (w i) (hw i))
    have he : permute v u.1 u.2 = w := by
      apply DFunLike.ext
      intro i
      rw [permute_apply, hu i]
    refine ⟨⟨u, ?_⟩, Subtype.ext he⟩
    rw [← real_det_permute, he, hdet]

end GrossCrossings.Directional.WindowSigned
