import GrossCrossings.Directional.GrossRationalRank

/-!
# Transport of an order along a ring embedding

The square of twice a quaternion minus its reduced trace is a
nonpositive integer. This relation recovers the real part of its
image under every unital ring homomorphism into the Hamilton algebra.
Thus an embedding preserves the original integral trace Gram matrix
and produces a conjugate copy of the order.
-/

namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderGram OrderSubring
noncomputable section

variable {p : ℕ} {S T : Subring H}

private theorem int_scalar (k : ℤ) : ((k:ℝ) : H) = (k:H) := by
  apply Quaternion.ext <;> simp

private theorem pure_of_negative_square (x : H) (k : ℤ)
    (hk : 0 ≤ (k:ℝ)) (he : x^2 = -(k:H)) : x.re = 0 := by
  have he' : x^2 = -((k:ℝ) : H) := by rw [int_scalar,he]
  have hn : Quaternion.normSq x = (k:ℝ) := by
    have h := congrArg Quaternion.normSq he'
    rw [map_pow,Quaternion.normSq_neg,Quaternion.normSq_coe] at h
    exact (sq_eq_sq₀ Quaternion.normSq_nonneg hk).mp h
  exact Quaternion.sq_eq_neg_normSq.mp (by rw [hn,he'])

private theorem det_basis (hp : 0 < p) (O : TraceBasis p S) :
    (basisMatrix O.basis).det ≠ 0 := by
  have h := discr_real p _ _ O.trace_eq O.discriminant
  rw [traceGram_det] at h
  intro he
  rw [he,mul_zero,zero_pow (by decide)] at h
  exact (show (p:ℝ)^2 ≠ 0 by positivity) h.symm

/-- No compatibility with quaternion involution or reduced trace
is imposed on the ring homomorphism. -/
theorem ring_map_re (hp : 0 < p) (O : TraceBasis p S)
    (f : S →+* H) (a : S) : (f a).re = (a:H).re := by
  obtain ⟨m,hm⟩ := reduced_trace_integral O.basis (det_basis hp O) a.property
  obtain ⟨n,hn⟩ := reduced_trace_integral O.basis (det_basis hp O) (a*a).property
  let k : ℤ := m^2-2*n
  have hk : (k:ℝ) = Quaternion.normSq (gross (a:H)) := by
    change (n:ℝ) = 2 * ((a:H)*(a:H)).re at hn
    simp only [k,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,hm,hn]
    simp [gross, Quaternion.normSq_def',Quaternion.re_mul]
    ring
  have he : 2*(a:H) - (m:H) = gross (a:H) := by
    apply Quaternion.ext <;> simp [gross, two_mul, hm]
  have hs : (2*a - (m:S))^2 = -(k:S) := by
    apply Subtype.ext
    rw [two_mul]
    push_cast
    rw [← two_mul,he,Quaternion.sq_eq_neg_normSq.mpr (by simp [gross]), ← hk,int_scalar]
  have h := congrArg f hs
  rw [map_pow,map_sub,map_mul,map_ofNat,map_intCast,map_neg,map_intCast] at h
  have hz := pure_of_negative_square _ k (by rw [hk]; exact Quaternion.normSq_nonneg) h
  simp [two_mul] at hz
  linarith only [hz,hm]

private theorem ring_map_pair (hp : 0 < p) (O : TraceBasis p S)
    (f : S →+* H) (a b : S) :
    (f a * star (f b)).re = ((a:H) * star (b:H)).re := by
  have h := ring_map_re hp O f (a*b)
  rw [map_mul] at h
  change (f a * f b).re = ((a:H)*(b:H)).re at h
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, ring_map_re hp O f] at h ⊢
  linarith only [h]

/-- The original integral Gram matrix also serves for the image
under any ring embedding. -/
theorem image_basis (hp : 0 < p) (O : TraceBasis p S)
    (f : S →+* H) (hf : Function.Injective f) :
    ∃ U : TraceBasis p f.range, U.T = O.T := by
  let e := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let b := O.basis.map e.toAddEquiv.toIntLinearEquiv
  have hb (i : Four) : (b i : H) = f (O.basis i) := by
    unfold b
    rw [Module.Basis.map_apply]
    rfl
  have h₁ : (b 0 : H) = 1 := by
    rw [hb,show O.basis 0 = 1 from Subtype.ext O.first_eq_one,map_one]
  refine ⟨⟨b,h₁,O.T,?_,O.discriminant⟩,rfl⟩
  rw [O.trace_eq]
  ext i j
  rw [basisMatrix,basisMatrix,traceGram_columns,traceGram_columns,hb,hb,ring_map_pair hp O f]

/-- The copy obtained by any ring embedding lies in the same
Hamilton conjugacy class. -/
theorem image_conjugate (hp : 0 < p) (O : TraceBasis p S)
    (f : S →+* H) (hf : Function.Injective f) : Conjugate S f.range := by
  obtain ⟨U,hu⟩ := image_basis hp O f hf
  apply conjugate_of_isometric hp O U
  exact iso_of_congruence hp O U (Q := 1) (by simp) (by simp [hu])

/-- An abstract algebra isomorphism already supplies a representative
in the target. No choice of an ambient conjugator is required as input. -/
theorem copy_in (hp : 0 < p) (O : TraceBasis p S) {A : Subalgebra ℚ H}
    (e : (Algebra.adjoin ℚ (S : Set H)) ≃ₐ[ℚ] A) :
    ∃ U : Subring H, U ≤ A.toSubring ∧ Nonempty (TraceBasis p U) ∧ Conjugate S U := by
  have hs : S ≤ (Algebra.adjoin ℚ (S : Set H)).toSubring :=
    fun _ hx => Algebra.subset_adjoin hx
  let f : S →+* H :=
    A.val.toRingHom.comp (e.toRingEquiv.toRingHom.comp (Subring.inclusion hs))
  have hf : Function.Injective f := by
    intro a b hab
    exact Subring.inclusion_injective hs (e.injective (Subtype.ext hab))
  obtain ⟨U,_⟩ := image_basis hp O f hf
  refine ⟨f.range,?_,⟨U⟩,image_conjugate hp O f hf⟩
  rintro _ ⟨a,rfl⟩
  exact (e (Subring.inclusion hs a)).property

end
end GrossCrossings.Directional.GrossBridge
