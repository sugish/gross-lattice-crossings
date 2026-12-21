import ArbitraryModel
import PureCommutators
import RescalePure
import LocalTensor

/-!
# A prescribed rational subalgebra, without choosing a symbol

The inputs concern the dimension, center and scalar extensions of the
specified subalgebra itself. The ambient Hamilton algebra fixes the
real form. No isomorphism is part of the input.
-/

open Filter
open scoped TensorProduct
namespace GrossCrossings.Directional.GrossBridge
open GrossModel

/-- The center consists of rational scalars. -/
def RationalCenter (A : Subalgebra ℚ H) : Prop :=
  ∀ z ∈ A, (∀ x ∈ A, z*x = x*z) → ∃ r : ℚ, z = (algebraMap ℚ H) r

/-- Division at a finite prime, tested on the scalar extension of A. -/
def LocalDivision (A : Subalgebra ℚ H) (l : ℕ) [Fact l.Prime] : Prop :=
  ∀ x : ℚ_[l] ⊗[ℚ] A, x ≠ 0 → IsUnit x

def IntrinsicModel (p : ℕ) (A : Subalgebra ℚ H) : Prop :=
  Module.finrank ℚ A = 4 ∧ RationalCenter A ∧
    ∀ (l : ℕ) [Fact l.Prime], LocalDivision A l ↔ l = p

private theorem nc_of_four {A : Subalgebra ℚ H}
    (h : Module.finrank ℚ A = 4) (hc : RationalCenter A) :
    ∃ x ∈ A, ∃ y ∈ A, x*y ≠ y*x := by
  by_contra! hn
  have hs : Function.Surjective (Algebra.linearMap ℚ A) := by
    intro z
    obtain ⟨r,hr⟩ := hc z z.2 (hn z z.2)
    exact ⟨r, Subtype.ext hr.symm⟩
  have hf := LinearMap.finrank_le_finrank_of_surjective hs
  rw [h, Module.finrank_self] at hf
  omega

private theorem scale_anti (n m : ℕ) (i j : H) (h : i*j = -(j*i)) :
    (n*i)*(m*j) = -((m*j)*(n*i)) := by
  have mul (r s : ℕ) (x y : H) : (r*x)*(s*y) = (r: H)*s*(x*y) := by
    rw [mul_assoc, ← mul_assoc x, (Nat.cast_commute s x).eq.symm, mul_assoc, mul_assoc]
  rw [mul, mul, h, mul_neg, (Nat.cast_commute n (m:H)).eq]

theorem central_presentation {A : Subalgebra ℚ H}
    (h : Module.finrank ℚ A = 4) (hc : RationalCenter A) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      Nonempty (QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(b : ℚ)) ≃ₐ[ℚ] A) := by
  obtain ⟨i,hi,j,hj,hzi,hzj,hri,hrj,ha⟩ := exists_pure_pair A (nc_of_four h hc)
  obtain ⟨n,a,_,h₁,hi₂⟩ := rescale_pure A hc hi hzi hri
  obtain ⟨m,b,_,h₂,hj₂⟩ := rescale_pure A hc hj hzj hrj
  exact ⟨a,b,h₁,h₂,⟨quaternionPresentation A h h₁ h₂
    (A.mul_mem (A.natCast_mem n) hi) (A.mul_mem (A.natCast_mem m) hj)
    hi₂ hj₂ (scale_anti n m i j ha)⟩⟩

private theorem definite_real {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ¬ ∃ w : Four → ℝ, w ≠ 0 ∧
      w 0 ^ 2 + a * w 1 ^ 2 + b * w 2 ^ 2 + (a:ℝ) * b * w 3 ^ 2 = 0 := by
  rintro ⟨w,hw,he⟩
  apply hw
  funext i
  change w i = (0:ℝ)
  by_contra hi
  have u : 0 ≤ (a:ℝ) * w 1 ^ 2 := by positivity
  have v : 0 ≤ (b:ℝ) * w 2 ^ 2 := by positivity
  have t : 0 ≤ (a:ℝ) * b * w 3 ^ 2 := by positivity
  have s := sq_nonneg (w 0)
  fin_cases i
  · have : 0 < w 0 ^ 2 := sq_pos_of_ne_zero hi
    linarith
  · have : 0 < (a:ℝ) * w 1 ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero hi)
    linarith
  · have : 0 < (b:ℝ) * w 2 ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero hi)
    linarith
  · have : 0 < (a:ℝ) * b * w 3 ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero hi)
    linarith

theorem intrinsic_ramified {p : ℕ} {A : Subalgebra ℚ H}
    (h : IntrinsicModel p A) : RamifiedModel p A := by
  obtain ⟨a,b,ha,hb,⟨e⟩⟩ := central_presentation h.1 h.2.1
  refine ⟨a,b,ha,hb,⟨e⟩,?_,?_,?_⟩
  · exact not_not.mp (mt (symbol_not_division_iff ℝ a b).mp (definite_real ha hb))
  · exact mt (symbol_split_iff ℝ ha hb).mp (definite_real ha hb)
  · intro l hl
    let f := symbol_local_equiv ℚ_[l] e
    have hd : (∀ x : QuaternionAlgebra ℚ_[l] (-(a : ℚ_[l])) 0 (-(b : ℚ_[l])),
        x ≠ 0 → IsUnit x) ↔ l = p := by
      rw [← h.2.2 l]
      constructor
      · intro u x hx
        simpa only [f.symm_apply_apply] using
          (u (f x) (f.map_ne_zero_iff.mpr hx)).map f.symm
      · intro u x hx
        simpa only [f.apply_symm_apply] using
          (u (f.symm x) (f.symm.map_ne_zero_iff.mpr hx)).map f
    exact ⟨hd, ((symbol_split_iff ℚ_[l] ha hb).trans
      (symbol_not_division_iff ℚ_[l] a b).symm).trans (not_congr hd)⟩

theorem intrinsic_maximum {p : ℕ} {A : Subalgebra ℚ H}
    (hp : p.Prime) (hs : 1468408 ≤ p) (hA : IntrinsicModel p A) :
    ExactMaximum A (maximalMaximum A) ∧ maximalMaximum A = matrixMaximum p ∧
    p < 6 * maximalMaximum A ∧ 23 * maximalMaximum A ≤ 8*p+121 :=
  prescribed_maximum hp hs (intrinsic_ramified hA)

theorem intrinsic_limits (A : ℕ → Subalgebra ℚ H)
    (hA : ∀ᶠ p in throughPrimes, IntrinsicModel p (A p)) :
    (∀ᶠ p in throughPrimes, RationalClass p (A p)) ∧
    (∀ᶠ p in throughPrimes, maximalMaximum (A p) = matrixMaximum p) ∧
    SpectrumStatement (fun p => maximalMaximum (A p)) ∧
    liminf (primeRatio (fun p => maximalMaximum (A p))) throughPrimes = 1/6 ∧
    limsup (primeRatio (fun p => maximalMaximum (A p))) throughPrimes = 8/23 ∧
    limsup (fun p : ℕ => 23*(maximalMaximum (A p) : ℤ)-8*(p:ℤ)) throughPrimes = 121 := by
  have hm := hA.mono (fun _ h => intrinsic_ramified h)
  exact ⟨prescribed_eventually A hm, prescribed_limits A hm⟩

end GrossCrossings.Directional.GrossBridge
