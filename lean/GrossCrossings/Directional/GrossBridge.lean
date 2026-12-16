import GrossCrossings.Directional.MatrixSpectrum
import GrossCrossings.OrderSubring
import GrossCrossings.PrimitiveContent

/-!
# From Hamilton order bases to the matrix maximum

The Gross image is an additive subgroup of the Hamilton quaternions.
Primitivity and shell counts below are intrinsic to that group.
-/

open Matrix
namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderGram OrderPresentation OrderSubring
noncomputable section

variable {p : ℕ} {M N : Mat}


private theorem corner_of_positive (hp : 0 < p) (hdet : M.det = 2*(p:ℤ))
    (hpol : ∃ k a b c x y, M = polar k a b c x y)
    (hdef : ∀ v : WitnessBridge.Point, v ≠ 0 → 0 < WitnessBridge.norm M v) :
    0 < M 2 2 ∧ 0 < M.adjugate 0 0 := by
  have hsym : M.IsSymm := by
    obtain ⟨k,a,b,c,x,y,rfl⟩ := hpol
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have ha : area M = M 2 2 * M.det := by
    obtain ⟨k,a,b,c,x,y,rfl⟩ := hpol
    exact area_polar k a b c x y
  have h₀ : 0 < M.adjugate 0 0 := by
    simpa [WitnessBridge.norm,Glue.value] using
      hdef (1,0,0) (by decide)
  have hv : (-M.adjugate 0 1, M.adjugate 0 0, (0:ℤ)) ≠ 0 :=
    fun he => h₀.ne' (congrArg (fun v : WitnessBridge.Point => v.2.1) he)
  have he : WitnessBridge.norm M (-M.adjugate 0 1, M.adjugate 0 0, 0) =
      M.adjugate 0 0 * area M := by
    simp only [WitnessBridge.norm,Glue.value,area, hsym.adjugate.apply 0 1]
    ring
  have hpos := hdef _ hv
  rw [he,ha,hdet] at hpos
  exact ⟨pos_of_mul_pos_left (pos_of_mul_pos_right hpos h₀.le) (by positivity), h₀⟩

/-- Either Sylvester chart in `Admissible` gives the chart used to
construct a quaternion basis. -/
theorem positive_corner (hp : 0 < p) (hm : Admissible p M) :
    0 < M 2 2 ∧ 0 < M.adjugate 0 0 := by
  have h := WitnessBridge.right_of_admissible hp hm
  exact corner_of_positive hp hm.1 hm.2.1 fun v hv =>
    lt_of_le_of_ne (h.nonneg v) (fun he => hv (h.definite v he.symm))

private theorem polar_of_even (hM : M.IsSymm) (he : ∀ i, Even (M i i)) :
    ∃ k a b c x y, M = polar k a b c x y := by
  obtain ⟨a,ha⟩ := he 0
  obtain ⟨c,hc⟩ := he 1
  obtain ⟨k,hk⟩ := he 2
  refine ⟨k,a,M 0 1,c,M 0 2,M 1 2,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [polar, ha,hc,hk,two_mul,hM.apply 0 1,hM.apply 0 2,hM.apply 1 2]

private theorem coords_injective : Function.Injective CountTransport.coords := by
  intro v w h
  exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))

/-- The positivity test is a consequence of the order data. -/
theorem polar_exists (hp : 0 < p) (O : IntegralOrderBasis p) :
    ∃ M : Mat, Admissible p M ∧ integralGram O.T = M.adjugate := by
  obtain ⟨M,hs,he,hd,hg⟩ := O.clifford_gram hp
  have hm := polar_of_even hs he
  refine ⟨M,⟨hd,hm,.inr (corner_of_positive hp hd hm ?_)⟩,hg.symm⟩
  intro v hv
  have hi : CountTransport.coords v ≠ 0 := by
    intro h
    exact hv (coords_injective (h.trans (by ext i; fin_cases i <;> rfl)))
  have hx := (O.presentation hp).positive _ hi
  change 0 < (integralGram O.T).toBilin' _ _ at hx
  rw [← hg,Matrix.toBilin'_apply',← CountTransport.value_dot] at hx
  exact hx

end
end GrossCrossings.Directional.GrossBridge
