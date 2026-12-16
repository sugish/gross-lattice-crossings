import GrossCrossings.Directional.GrossBridge
import GrossCrossings.Directional.GrossSubring

/-!
# Intrinsic primitive shells of Hamilton orders

The Gross projection of a subring is an additive subgroup. Its signed
primitive shells count quaternion elements, independent of coordinates.
A trace basis identifies this group additively with the coordinate
lattice. Both divisibility and the norm are transported exactly.
-/

open Matrix
namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderGram OrderPresentation OrderSubring
noncomputable section

variable {p : ℕ} {M N : Mat} {S T : Subring H}

/-- The Gross projection on Hamilton quaternions. -/
def projection : H →+ H where
  toFun := gross
  map_zero' := by
    apply Quaternion.ext <;> simp [gross]
    exact neg_zero
  map_add' x y := by apply Quaternion.ext <;> simp [gross] <;> ring

/-- The actual image of all order elements, with the scalar kernel removed. -/
def lattice (S : Subring H) : AddSubgroup H := S.toAddSubgroup.map projection

theorem lattice_mem (S : Subring H) (z : H) :
    z ∈ lattice S ↔ ∃ a ∈ S, gross a = z := Iff.rfl

/-- Divisibility is tested in the additive group of the lattice itself. -/
def Primitive {A : Type*} [AddCommGroup A] (x : A) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ y : A, x ≠ m • y

theorem primitive_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (x : A) : Primitive (e x) ↔ Primitive x := by
  constructor
  · intro h m hm y he
    apply h m hm (e y)
    rw [he,map_nsmul]
  intro h m hm y he
  apply h m hm (e.symm y)
  apply e.injective
  rw [he,map_nsmul,e.apply_symm_apply]

/-- Signed primitive representation numbers on actual quaternion points. -/
def reps (S : Subring H) (n : ℤ) : ℕ :=
  {z : lattice S | Primitive z ∧ Quaternion.normSq z.val = (n:ℝ)}.ncard

/-- Integral isometry of the two actual Gross lattices. -/
def Isometric (S T : Subring H) : Prop :=
  ∃ e : lattice S ≃+ lattice T, ∀ x, Quaternion.normSq (e x).val = Quaternion.normSq x.val

theorem reps_eq_of_isometric (h : Isometric S T) : reps S = reps T := by
  obtain ⟨e,he⟩ := h
  funext n
  unfold reps
  apply Set.ncard_congr (fun x _ => e x)
  · intro a ha
    exact ⟨(primitive_map e a).mpr ha.1,(he a).trans ha.2⟩
  · exact fun _ _ _ _ h => e.injective h
  · intro b hb
    obtain ⟨a,rfl⟩ := e.surjective b
    exact ⟨a,⟨(primitive_map e a).mp hb.1,(he a).symm.trans hb.2⟩,rfl⟩

private def insertZero (x : Plane.Vec) : Four → ℤ := Fin.cons 0 x

private theorem lift_add (B : Matrix Four Four ℝ) (x y : Plane.Vec) :
    liftVec B (x+y) = liftVec B x + liftVec B y := by
  have h : insertZero (x+y) = insertZero x + insertZero y := by
    funext i
    exact Fin.cases (by rfl) (fun _ => by rfl) i
  change evaluate B (insertZero (x+y)) = evaluate B (insertZero x) + evaluate B (insertZero y)
  rw [h, map_add]

/-- Coordinates form an additive equivalence, not just a bijection of
the underlying sets. -/
def chart (hp : 0 < p) (O : TraceBasis p S) : Plane.Vec ≃+ lattice S where
  toEquiv := (O.toOrderBasis.presentation hp).point.trans
    (Equiv.subtypeEquivRight (fun z => by
      change (∃ a, InSpan (basisMatrix O.basis) a ∧ gross a = z) ↔ z ∈ lattice S
      simp only [inSpan_basisMatrix_iff,lattice_mem]))
  map_add' x y := by
    apply Subtype.ext
    change projection (liftVec (basisMatrix O.basis) (x+y)) =
      projection (liftVec (basisMatrix O.basis) x) + projection (liftVec (basisMatrix O.basis) y)
    rw [lift_add,map_add]

theorem chart_norm (hp : 0 < p) (O : TraceBasis p S) (x : Plane.Vec) :
    Quaternion.normSq (chart hp O x).val = ((integralGram O.T).toBilin' x x : ℝ) :=
  ((O.toOrderBasis.presentation hp).norm_cast x).symm

def triple : CountTransport.Triple ≃+ Plane.Vec where
  toFun := CountTransport.coords
  invFun x := (x 0,x 1,x 2)
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl

theorem triple_primitive (v : CountTransport.Triple) :
    Primitive v ↔ sixPrimitive v := by
  obtain ⟨x,y,z⟩ := v
  have ha : sixPrimitive (x,y,z) ↔ Family.accepted true x y z := by
    simp only [sixPrimitive,Family.accepted,Nat.gcd_assoc,forall_true_left]
  rw [ha,PrimitiveContent.accepted_iff]
  constructor
  · intro h m hm
    rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩
    exact h m hm (a,b,c) (by simp)
  intro h m hm v he
  obtain ⟨a,b,c⟩ := v
  change (x,y,z) = (m • a,m • b,m • c) at he
  simp only [Prod.mk.injEq,nsmul_eq_mul] at he
  exact h m hm ⟨⟨a,he.1⟩,⟨b,he.2.1⟩,⟨c,he.2.2⟩⟩

theorem reps_eq_count (hp : 0 < p) (O : TraceBasis p S)
    (he : integralGram O.T = M.adjugate) : reps S = count M := by
  let e := triple.trans (chart hp O)
  funext n
  have hs (v : CountTransport.Triple) :
      (Primitive (e v) ∧ Quaternion.normSq (e v).val = (n:ℝ)) ↔
      (sixPrimitive v ∧ Glue.value M.adjugate v.1 v.2.1 v.2.2 = n) := by
    rw [primitive_map,triple_primitive]
    change (_ ∧ Quaternion.normSq (chart hp O (CountTransport.coords v)).val = _) ↔ _
    rw [chart_norm,he,toBilin'_apply',← CountTransport.value_dot,Int.cast_inj]
  symm
  unfold count reps
  apply Set.ncard_congr (fun x _ => e x)
  · exact fun x hx => (hs x).mpr hx
  · exact fun _ _ _ _ h => e.injective h
  · intro b hb
    obtain ⟨a,rfl⟩ := e.surjective b
    exact ⟨a,(hs a).mp hb,rfl⟩

private def matrixAction (Q : Mat) (hu : IsUnit Q.det) : Plane.Vec ≃+ Plane.Vec where
  toFun := Q.mulVec
  invFun := (Q⁻¹).mulVec
  left_inv x := by rw [mulVec_mulVec,Matrix.nonsing_inv_mul Q hu,Matrix.one_mulVec]
  right_inv x := by rw [mulVec_mulVec,Matrix.mul_nonsing_inv Q hu,Matrix.one_mulVec]
  map_add' := Matrix.mulVec_add Q

private theorem pullback (G Q : Mat) (x y : Plane.Vec) :
    (Qᵀ * G * Q).toBilin' x y = G.toBilin' (Q *ᵥ x) (Q *ᵥ y) := by
  rw [Matrix.toBilin'_apply',Matrix.toBilin'_apply', ← mulVec_mulVec,
    ← mulVec_mulVec,Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

theorem iso_of_congruence (hp : 0 < p) (O : TraceBasis p S) (U : TraceBasis p T)
    {Q : Mat} (hu : IsUnit Q.det)
    (he : integralGram U.T = Qᵀ * integralGram O.T * Q) : Isometric S T := by
  let e := (chart hp U).symm.trans ((matrixAction Q hu).trans (chart hp O))
  have h (x : lattice T) : Quaternion.normSq (e x).val = Quaternion.normSq x.val := by
    obtain ⟨v,rfl⟩ := (chart hp U).surjective x
    have hi : e (chart hp U v) = chart hp O (Q *ᵥ v) := by
      simp only [e, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
      rfl
    rw [hi, chart_norm,chart_norm,he,pullback]
  refine ⟨e.symm,fun x => ?_⟩
  have hh := h (e.symm x)
  rwa [e.apply_symm_apply, eq_comm] at hh

private theorem pair_symmetric (hp : 0 < p) (O : TraceBasis p S) (x y : Plane.Vec) :
    (integralGram O.T).toBilin' x y = (integralGram O.T).toBilin' y x :=
  (O.toOrderBasis.presentation hp).symmetric x y

theorem congruence_of_iso (hp : 0 < p) (O : TraceBasis p S) (U : TraceBasis p T)
    (he : Isometric S T) : ∃ Q : Mat, integralGram U.T = Qᵀ * integralGram O.T * Q := by
  obtain ⟨e,he⟩ := he
  let v := (chart hp U).trans (e.symm.trans (chart hp O).symm)
  have hv (x : Plane.Vec) :
      (integralGram U.T).toBilin' x x = (integralGram O.T).toBilin' (v x) (v x) := by
    apply Int.cast_injective (α := ℝ)
    rw [← chart_norm hp U, ← chart_norm hp O]
    have h : e (chart hp O (v x)) = chart hp U x := by
      simp only [v, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
    exact (congrArg (fun z : lattice T => Quaternion.normSq z.val) h.symm).trans (he _)
  have hv' (x y : Plane.Vec) :
      (integralGram U.T).toBilin' x y =
      (integralGram O.T).toBilin' (v x) (v y) := by
    have h := hv (x+y)
    simp only [map_add, LinearMap.add_apply] at h
    rw [pair_symmetric hp U y x,pair_symmetric hp O (v y) (v x)] at h
    linarith only [h,hv x,hv y]
  let V : Plane.Vec ≃ₗ[ℤ] Plane.Vec := v.toIntLinearEquiv
  let Q : Mat := LinearMap.toMatrix' V.toLinearMap
  have hq (x : Plane.Vec) : Q *ᵥ x = v x := LinearMap.toMatrix'_mulVec V.toLinearMap x
  have hg (x y : Plane.Vec) :
      (integralGram U.T).toBilin' x y =
        (Qᵀ * integralGram O.T * Q).toBilin' x y := by rw [pullback,hq,hq,hv']
  refine ⟨Q,?_⟩
  ext i j
  have h := hg (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.toBilin'_apply', Matrix.mulVec_single_one, dotProduct, Pi.single_apply] using h

/-- For two trace bases, arbitrariness of coordinates is exactly the
integral congruence used by `WeakCovers`. No count or rigidity hypothesis
is needed. -/
theorem isometric_iff (hp : 0 < p) (O : TraceBasis p S) (U : TraceBasis p T)
    (hm : Admissible p M) (hn : Admissible p N)
    (hg : integralGram O.T = M.adjugate) (hg' : integralGram U.T = N.adjugate) :
    Isometric S T ↔ ∃ Q : Mat, N.adjugate = Qᵀ * M.adjugate * Q := by
  constructor
  · intro he
    obtain ⟨Q,hQ⟩ := congruence_of_iso hp O U he
    exact ⟨Q, by rwa [hg,hg'] at hQ⟩
  rintro ⟨Q,hQ⟩
  have hu := Int.isUnit_iff.mpr (adjugate_isometry_det hp hm.1 hn.1 hQ)
  exact iso_of_congruence hp O U hu (by rwa [hg,hg'])

/-- A one-sided common cutoff for the actual projected order lattices.
The comparison runs over all embedded subrings possessing a trace basis
of discriminant p². Distinctness here means nonisometry of Gross lattices. -/
def OrderCovers (p B : ℕ) : Prop :=
  ∀ S T : Subring H, Nonempty (TraceBasis p S) → Nonempty (TraceBasis p T) →
    Isometric S T ∨ ∃ n : ℤ, 0 < n ∧ n ≤ (B:ℤ) ∧ reps T n < reps S n

/-- As for `matrixMaximum`, this is the least cutoff whenever a cutoff exists. -/
def grossMaximum (p : ℕ) : ℕ := sInf {B : ℕ | OrderCovers p B}

/-- The only reverse-direction input is realization by a multiplication-closed
integral order basis. There is no classification or bijectivity hypothesis. -/
def Realizes (p : ℕ) : Prop :=
  ∀ M : Mat, Admissible p M → ∃ O : IntegralOrderBasis p, integralGram O.T = M.adjugate

variable {B : ℕ}

/-- An upper bound on matrices is an upper bound for order lattices,
independently of the realization of every matrix. -/
theorem of_matrix_cutoff (hp : 0 < p) (h : WeakCovers p B) : OrderCovers p B := by
  rintro S T ⟨O⟩ ⟨U⟩
  obtain ⟨M,hm,hg⟩ := polar_exists hp O.toOrderBasis
  obtain ⟨N,hn,hg'⟩ := polar_exists hp U.toOrderBasis
  rw [isometric_iff hp O U hm hn hg hg', reps_eq_count hp O hg, reps_eq_count hp U hg']
  exact h M N hm hn

theorem cutoff_iff (hp : 0 < p) (hr : Realizes p) :
    OrderCovers p B ↔ WeakCovers p B := by
  refine ⟨?_,of_matrix_cutoff hp⟩
  intro h M N hm hn
  obtain ⟨V,hV⟩ := hr M hm
  obtain ⟨W,hW⟩ := hr N hn
  obtain ⟨O,_,hO⟩ := subring_realization hp V
  obtain ⟨U,_,hU⟩ := subring_realization hp W
  have hg : integralGram O.T = M.adjugate := hO.symm ▸ hV
  have hg' : integralGram U.T = N.adjugate := hU.symm ▸ hW
  have hh := h _ _ ⟨O⟩ ⟨U⟩
  rwa [isometric_iff hp O U hm hn hg hg', reps_eq_count hp O hg, reps_eq_count hp U hg'] at hh

theorem maximum_eq (hp : 0 < p) (hr : Realizes p) :
    grossMaximum p = matrixMaximum p := by
  unfold grossMaximum matrixMaximum
  congr 1
  ext B
  exact cutoff_iff hp hr

/-- The unconditional cutoff also ensures that the definition is a
genuine minimum at all large primes. -/
theorem gross_cover (hp : p.Prime) (hg : 138240 ≤ p) :
    OrderCovers p (grossMaximum p) :=
  Nat.sInf_mem (s := {b | OrderCovers p b})
    ⟨p/2, of_matrix_cutoff hp.pos (weakCovers_half hp hg)⟩

theorem gross_le_matrix (hp : p.Prime) (hg : 138240 ≤ p) :
    grossMaximum p ≤ matrixMaximum p :=
  Nat.sInf_le (s := {b | OrderCovers p b})
    (of_matrix_cutoff hp.pos (matrix_cover hp hg))

open Filter Topology

/-- The complete statement about the lower limit and cluster set for a
chosen cutoff sequence. -/
def SpectrumStatement (f : ℕ → ℕ) : Prop :=
    liminf (primeRatio f) throughPrimes = 1/6 ∧
    (primeSpectrum (primeRatio f)).Infinite ∧
    (primeSpectrum (primeRatio f)).Countable ∧
    (∀ t : ℝ, 1/6 < t → Set.Finite (primeSpectrum (primeRatio f) ∩ Set.Ici t)) ∧
    (∀ x : ℝ, 1/6 < x → x ∈ primeSpectrum (primeRatio f) → AxisSlope x) ∧
    (∀ x : ℝ, AccPt x (𝓟 (primeSpectrum (primeRatio f))) ↔ x = 1/6)

theorem transfer_spectrum {f : ℕ → ℕ}
    (he : ∀ᶠ q in throughPrimes, f q = matrixMaximum q) (h : FullMatrixSpectrum) :
    SpectrumStatement f := by
  have hh : primeRatio f =ᶠ[throughPrimes] primeRatio matrixMaximum := by
    filter_upwards [he] with q hq
    rw [primeRatio,primeRatio,hq]
  have hs : primeSpectrum (primeRatio f) = primeSpectrum (primeRatio matrixMaximum) := by
    unfold primeSpectrum MapClusterPt
    rw [Filter.map_congr hh]
  unfold SpectrumStatement
  rw [hs, Filter.liminf_congr hh]
  exact h

theorem gross_spectrum (hr : ∀ᶠ q in throughPrimes, Realizes q) (h : FullMatrixSpectrum) :
    SpectrumStatement grossMaximum := by
  apply transfer_spectrum _ h
  refine eventually_inf_principal.mpr ?_
  filter_upwards [eventually_inf_principal.mp hr] with q hq
  intro hprime
  exact maximum_eq (Nat.Prime.pos hprime) (hq hprime)

end
end GrossCrossings.Directional.GrossBridge
