import GrossCrossings.Directional.GrossLatticeBridge
import GrossCrossings.Directional.PairConjugacy
import GrossCrossings.Directional.GrossTraceLift
import GrossCrossings.Nonconjugacy

/-!
# Recovering a conjugacy from an integral isometry of Gross lattices

After the first two basis vectors agree under conjugation, the error
on the third either vanishes or reverses all three intertwining
relations. The global minus sign preserves the entire additive lattice.
-/

open Matrix
namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderGram OrderPresentation OrderSubring
noncomputable section

variable {p : ℕ} {S T : Subring H}

theorem point_pure (x : lattice S) : x.val.re = 0 := by
  obtain ⟨a,_,ha⟩ := (lattice_mem S x.val).mp x.property
  rw [← ha]
  simp [gross]

private theorem add_norm (x y : H) :
    Quaternion.normSq (x+y) = Quaternion.normSq x + Quaternion.normSq y +
      2 * (x * star y).re := by
  simp only [Quaternion.normSq_def', Quaternion.re_mul, Quaternion.re_star,
    Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star,Quaternion.re_add,
    Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add]
  ring

private theorem preserve_pair (e : lattice S ≃+ lattice T)
    (he : ∀ x, Quaternion.normSq (e x).val = Quaternion.normSq x.val)
    (x y : lattice S) :
    (x.val * star y.val).re = ((e x).val * star (e y).val).re := by
  have h := he (x+y)
  rw [map_add] at h
  change Quaternion.normSq ((e x).val+(e y).val) = Quaternion.normSq (x.val+y.val) at h
  rw [add_norm,add_norm,he,he] at h
  linarith only [h]

private def generator (hp : 0 < p) (O : TraceBasis p S) (i : Fin 3) : lattice S :=
  chart hp O (Pi.single i 1)

private theorem generator_pair (hp : 0 < p) (O : TraceBasis p S) (i j : Fin 3) :
    ((generator hp O i).val * star (generator hp O j).val).re =
      (integralGram O.T i j : ℝ) := by
  have h := (O.toOrderBasis.presentation hp).pair (Pi.single i 1) (Pi.single j 1)
  change (((integralGram O.T).toBilin' (Pi.single i 1) (Pi.single j 1)) : ℝ) =
    ((generator hp O i).val * star (generator hp O j).val).re at h
  rw [← h]
  simp [Matrix.toBilin'_apply',dotProduct,Pi.single_apply]

private theorem commutator_norm {x y : H} (hx : x.re = 0) (hy : y.re = 0) :
    Quaternion.normSq (x*y-y*x) = 4 * areaSq x y := by
  simp only [Quaternion.normSq_def', areaSq, Quaternion.re_mul,
    Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,Quaternion.re_star,
    Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star,Quaternion.re_sub,
    Quaternion.imI_sub,Quaternion.imJ_sub,Quaternion.imK_sub,hx,hy]
  ring

/-- The first two projected order generators cannot commute: their
commutator has strictly positive norm by the principal minor of the Gram. -/
theorem noncommuting (hp : 0 < p) (O : TraceBasis p S) :
    (generator hp O 0).val * (generator hp O 1).val ≠
      (generator hp O 1).val * (generator hp O 0).val := by
  obtain ⟨M,hm,hg⟩ := polar_exists hp O.toOrderBasis
  change integralGram O.T = M.adjugate at hg
  have ha : 0 < area M := by
    have hc := (positive_corner hp hm).1
    have hd : 0 < M.det := by rw [hm.1]; positivity
    obtain ⟨k,a,b,c,x,y,rfl⟩ := hm.2.1
    rw [area_polar]
    exact mul_pos hc hd
  have hv : 0 < areaSq (generator hp O 0).val (generator hp O 1).val := by
    rw [areaSq,Quaternion.normSq_def,Quaternion.normSq_def,
      generator_pair,generator_pair,generator_pair,hg]
    unfold area at ha
    exact_mod_cast ha
  intro he
  have h := commutator_norm (point_pure (generator hp O 0)) (point_pure (generator hp O 1))
  rw [he,sub_self,map_zero] at h
  exact (mul_pos (by norm_num) hv).ne' h.symm

private theorem on_generators (hp : 0 < p) (O : TraceBasis p S)
    (u v : lattice S →+ H) (h : ∀ i, u (generator hp O i) = v (generator hp O i)) :
    ∀ z, u z = v z := by
  intro z
  obtain ⟨x,rfl⟩ := (chart hp O).surjective z
  have hx : x = ∑ i, x i • (Pi.single i 1 : Plane.Vec) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  simp only [map_sum,map_zsmul]
  exact Finset.sum_congr rfl (fun i _ => congrArg (fun w : H => x i • w) (h i))

private theorem extend_intertwining (hp : 0 < p) (O : TraceBasis p S)
    (e : lattice S ≃+ lattice T) (q : H)
    (h : ∀ i, q * (generator hp O i).val = (e (generator hp O i)).val * q) :
    ∀ z : lattice S, q * z.val = (e z).val * q := by
  let u := (AddMonoidHom.mulLeft q).comp (lattice S).subtype
  let v := (AddMonoidHom.mulRight q).comp ((lattice T).subtype.comp e.toAddMonoidHom)
  exact on_generators hp O u v h

/-- A norm isometry of Gross lattices has a global choice of sign
after which it is induced by conjugation. -/
theorem lattice_conjugacy (hp : 0 < p) (O : TraceBasis p S) (hi : Isometric S T) :
    ∃ q : H, q ≠ 0 ∧ ∃ e : lattice S ≃+ lattice T,
      ∀ z, q * z.val = (e z).val * q := by
  obtain ⟨e,he⟩ := hi
  let v := generator hp O
  let x := (v 0).val
  let y := (v 1).val
  let z := (v 2).val
  let X := (e (v 0)).val
  let Y := (e (v 1)).val
  let Z := (e (v 2)).val
  have hne : x * y ≠ y * x := noncommuting hp O
  have hx₀ : x ≠ 0 := by intro h; exact hne (by rw [h,zero_mul,mul_zero])
  obtain ⟨q,hq,hx,hy⟩ := pair_conjugacy (point_pure (v 0)) (point_pure (v 1))
    (point_pure (e (v 0))) (point_pure (e (v 1))) (he _).symm (he _).symm
    (preserve_pair e he _ _) hx₀ hne
  let r := Z*q-q*z
  by_cases hr : r = 0
  · refine ⟨q,hq,e,extend_intertwining hp O e q ?_⟩
    intro i
    fin_cases i
    · exact hx
    · exact hy
    exact (sub_eq_zero.mp hr).symm
  have hrx : r*x = -(X*r) := inter_diff (point_pure (v 0)) (point_pure (v 2))
    (point_pure (e (v 0))) (point_pure (e (v 2))) (preserve_pair e he _ _) hx
  have hry : r*y = -(Y*r) := inter_diff (point_pure (v 1)) (point_pure (v 2))
    (point_pure (e (v 1))) (point_pure (e (v 2))) (preserve_pair e he _ _) hy
  have hrz : r*z = -(Z*r) := self_diff (point_pure (v 2))
    (point_pure (e (v 2))) (he _).symm
  let e' := e.trans (AddEquiv.neg (lattice T))
  refine ⟨r,hr,e',extend_intertwining hp O e' r ?_⟩
  intro i
  change r * (v i).val = -(e (v i)).val * r
  erw [neg_mul]
  fin_cases i
  · exact hrx
  · exact hry
  exact hrz

open Orders (innerConjugation)

/-- Conjugacy by a unit of the ambient Hamilton algebra. -/
def Conjugate (S T : Subring H) : Prop :=
  ∃ q : Hˣ, S.map (innerConjugation q).toRingHom = T

private theorem inner_re (q : Hˣ) (x : H) :
    (innerConjugation q x).re = x.re := by
  have hr (a b : H) : (a*b).re = (b*a).re := by rw [Quaternion.re_mul,Quaternion.re_mul]; ring
  change ((q:H)*x*↑q⁻¹).re = x.re
  rw [hr,← mul_assoc,Units.inv_mul,one_mul]

private theorem inner_norm (q : Hˣ) (x : H) :
    Quaternion.normSq (innerConjugation q x) = Quaternion.normSq x := by
  change Quaternion.normSq ((q:H)*x*(↑q⁻¹:H)) = Quaternion.normSq x
  rw [map_mul,map_mul,mul_right_comm,← map_mul,Units.mul_inv,map_one,one_mul]

private theorem inner_gross (q : Hˣ) (x : H) :
    innerConjugation q (gross x) = gross (innerConjugation q x) := by
  have hs (r : ℝ) : innerConjugation q (r:H) = (r:H) := by
    change (q:H)*(r:H)*↑q⁻¹ = (r:H)
    erw [← Quaternion.coe_commutes,mul_assoc,Units.mul_inv,mul_one]
  have he : innerConjugation q (star x) = star (innerConjugation q x) := by
    apply add_left_cancel (a := innerConjugation q x)
    rw [← map_add, Quaternion.self_add_star', Quaternion.self_add_star', inner_re, hs]
  rw [gross,gross,map_sub,he]

/-- Restriction of an ambient conjugation to the two Gross images. -/
theorem isometric_of_conjugate (h : Conjugate S T) : Isometric S T := by
  obtain ⟨q,hq⟩ := h
  let J := innerConjugation q
  have hs (x : H) (hx : x ∈ S) : J x ∈ T := by
    rw [← hq]
    exact Subring.mem_map.mpr ⟨x,hx,rfl⟩
  have hI (x : lattice S) : J x.val ∈ lattice T := by
    obtain ⟨a,ha,he⟩ := (lattice_mem S _).mp x.property
    exact (lattice_mem T _).mpr ⟨J a, hs _ ha, by rw [← he]; exact (inner_gross q a).symm⟩
  let f : lattice S →+ lattice T :=
    (J.toAddEquiv.toAddMonoidHom.comp (lattice S).subtype).codRestrict (lattice T) hI
  have hf : Function.Bijective f := by
    refine ⟨fun a b he => Subtype.ext (J.injective (congrArg Subtype.val he)), ?_⟩
    intro b
    obtain ⟨a,ha,he⟩ := (lattice_mem T _).mp b.property
    rw [← hq] at ha
    obtain ⟨x,hx,hx'⟩ := Subring.mem_map.mp ha
    refine ⟨⟨gross x,(lattice_mem _ _).mpr ⟨x,hx,rfl⟩⟩,Subtype.ext ?_⟩
    change innerConjugation q (gross x) = b.val
    change innerConjugation q x = a at hx'
    rw [inner_gross,hx',he]
  exact ⟨AddEquiv.ofBijective f hf,fun x => inner_norm q x.val⟩

/-- Equality of the Gross images under conjugation recovers equality
of the full orders by trace parity. -/
theorem conjugate_of_isometric (hp : 0 < p) (O : TraceBasis p S) (U : TraceBasis p T)
    (h : Isometric S T) : Conjugate S T := by
  obtain ⟨q,hq,e,he⟩ := lattice_conjugacy hp O h
  let u : Hˣ := Units.mk0 q hq
  let J := innerConjugation u
  have hJ (x : lattice S) : J x.val = (e x).val := by
    change (u:H) * x.val * (↑u⁻¹:H) = (e x).val
    have h' : (u:H)*x.val = (e x).val*(u:H) := he x
    rw [h',mul_assoc,Units.mul_inv,mul_one]
  have hL (a : H) : J a ∈ lattice T ↔ a ∈ lattice S := by
    constructor
    · intro ha
      obtain ⟨x,hx⟩ := e.surjective ⟨J a,ha⟩
      have h' : x.val = a := J.injective ((hJ x).trans (congrArg Subtype.val hx))
      exact h' ▸ x.property
    intro ha
    exact (hJ ⟨a,ha⟩).symm ▸ (e ⟨a,ha⟩).property
  have hS (a : H) : J a ∈ T ↔ a ∈ S := by
    constructor
    · intro ha
      apply trace_lift U O ha (inner_re u _).symm (inner_norm u _).symm
      apply (lattice_mem S _).mp
      apply (hL _).mp
      exact (lattice_mem T _).mpr ⟨J a,ha,(inner_gross u a).symm⟩
    intro ha
    apply trace_lift O U ha (inner_re u _) (inner_norm u _)
    apply (lattice_mem T _).mp
    rw [show gross (J a) = J (gross a) from (inner_gross u a).symm]
    exact (hL _).mpr ((lattice_mem S _).mpr ⟨a,ha,rfl⟩)
  refine ⟨u,Subring.ext fun y => ?_⟩
  obtain ⟨a,rfl⟩ := J.surjective y
  rw [hS]
  constructor
  · intro ha
    obtain ⟨b,hb,hb'⟩ := Subring.mem_map.mp ha
    exact (J.injective hb') ▸ hb
  intro ha
  exact Subring.mem_map.mpr ⟨a,ha,rfl⟩

theorem conjugate_iff (hp : 0 < p) (O : TraceBasis p S) (U : TraceBasis p T) :
    Conjugate S T ↔ Isometric S T :=
  ⟨isometric_of_conjugate,conjugate_of_isometric hp O U⟩

end
end GrossCrossings.Directional.GrossBridge
