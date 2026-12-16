import GrossCrossings.Directional.GrossConjugacy
import GrossCrossings.Directional.OrderNorm

/-!
# Two integral pure generators for a rational quaternion presentation

Choose a pair of noncommuting Gross vectors x,y and replace y by its
commutator with x. Both resulting vectors belong to the order, have
strictly positive integral norms, and anticommute.
-/

namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderSubring

variable {p : ℕ} {S : Subring H} (O : TraceBasis p S)
include O

/-- Every order element has integral reduced norm, without a choice
of coordinates in the conclusion. -/
theorem order_normSq_integer {x : H} (hx : x ∈ S) :
    ∃ a : ℤ, (a : ℝ) = Quaternion.normSq x := by
  let z : S := ⟨x,hx⟩
  have h : (∑ i, O.basis.repr z i • (O.basis i : H)) = x := by
    simpa using congrArg (fun y : S => (y : H)) (O.basis.sum_repr z)
  exact ⟨_,(orderNorm_cast O (fun i => O.basis.repr z i)).trans
    (congrArg Quaternion.normSq h)⟩

private theorem projected_mem (x : lattice S) : x.val ∈ S := by
  obtain ⟨z,hz,h⟩ := (lattice_mem S _).mp x.property
  obtain ⟨a,ha⟩ := order_normSq_integer O hz
  obtain ⟨b,hb⟩ := order_normSq_integer O (S.add_mem hz S.one_mem)
  have ht : ((b-a-1 : ℤ) : ℝ) = 2*z.re := by
    push_cast
    rw [ha,hb,Quaternion.normSq_add,map_one,star_one,mul_one]
    ring
  have hstar : star z ∈ S := by
    have hs : z + star z = ((b-a-1 : ℤ) : H) := by
      rw [Quaternion.self_add_star',← ht,Quaternion.coe_intCast]
    simpa only [← hs,add_sub_cancel_left] using
      S.sub_mem (intCast_mem S (b-a-1)) hz
  rw [← h]
  exact S.sub_mem hz hstar

private theorem negative_square {i : H} (h : i ∈ S) (hi : i ≠ 0) (hre : i.re = 0) :
    ∃ a : ℕ, 0 < a ∧ i*i = -(a:H) := by
  obtain ⟨n,hn⟩ := order_normSq_integer O h
  have hpos : 0 < n := by
    have hn' : 0 < (n:ℝ) := hn.symm ▸
      lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.mpr hi).symm
    exact_mod_cast hn'
  refine ⟨n.toNat, by omega, ?_⟩
  have he : (n.toNat:ℝ) = Quaternion.normSq i := by
    rw [←hn]
    exact_mod_cast Int.toNat_of_nonneg hpos.le
  rw [← sq,Quaternion.sq_eq_neg_normSq.mpr hre,← he,Quaternion.coe_natCast]

private theorem pure_of_noncommuting {x y : lattice S}
    (hn : x.val * y.val ≠ y.val * x.val) :
    ∃ (a b : ℕ) (i j : H), 0 < a ∧ 0 < b ∧ i ∈ S ∧ j ∈ S ∧ i ≠ 0 ∧ j ≠ 0 ∧
      i.re = 0 ∧ j.re = 0 ∧ i*i = -(a:H) ∧ j*j = -(b:H) ∧ i*j = -(j*i) := by
  let i := x.val
  let j := y.val * i - i * y.val
  have hini : i ≠ 0 := by
    intro hz
    change x.val = 0 at hz
    exact hn (by rw [hz,zero_mul,mul_zero])
  have hjni : j ≠ 0 := sub_ne_zero.mpr hn.symm
  have hi : i ∈ S := projected_mem O x
  have hy := projected_mem O y
  have hj : j ∈ S := S.sub_mem (S.mul_mem hy hi) (S.mul_mem hi hy)
  have hi0 : i.re = 0 := point_pure x
  have hj0 : j.re = 0 := by simp only [j, Quaternion.re_sub,Quaternion.re_mul]; ring
  have hji : j*i = -(i*j) :=
    inter_diff (q := i) hi0 (point_pure y) hi0 (point_pure y) rfl rfl
  obtain ⟨a,ha,hi2⟩ := negative_square O hi hini hi0
  obtain ⟨b,hb,hj2⟩ := negative_square O hj hjni hj0
  exact ⟨a,b,i,j,ha,hb,hi,hj,hini,hjni,hi0,hj0,hi2,hj2,by rw [hji,neg_neg]⟩

omit O

/-- The norm parameters are positive integers. Primality is not needed. -/
theorem order_pure_pair (hp : 0 < p) (U : TraceBasis p S) :
    ∃ (a b : ℕ) (i j : H), 0 < a ∧ 0 < b ∧ i ∈ S ∧ j ∈ S ∧ i ≠ 0 ∧ j ≠ 0 ∧
      i.re = 0 ∧ j.re = 0 ∧ i*i = -(a:H) ∧ j*j = -(b:H) ∧ i*j = -(j*i) :=
  pure_of_noncommuting U (noncommuting hp U)

end GrossCrossings.Directional.GrossBridge
