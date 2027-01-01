import GrossCrossings.Directional.LensAddition44
import GrossCrossings.Directional.LensLiftSteps44
import GrossCrossings.Directional.LensStrideTransfer44

/-! # Multiplication on either factor raises the support threshold

A single chain of transfers on one join works for both projections.
The equality is in the relative homotopy group of the product skeleton.
-/

namespace GrossCrossings.Directional.LensClassPower44

open LensSphere31 LensJoinDim41 LensFactorLift42 LensPowerSteps43
open LensProductDomain43 LensBased44 LensLiftSteps44 LensAddition44

variable {p N m n s k j : ℕ} [Fintype (C p)] [NeZero p]
  {f g : X p N m → E n × ℝ}

theorem steps (hd : m+1 < 4*n) (side : Bool) (hf : Good (s+1) f)
    (hg : Good (s+1) g) (h : Steps s j f g) :
    letI := addition p N m n s hd
    cls (pull side g hg) = (p^j) • cls (pull side f hf) := by
  let _ := addition p N m n s hd
  induction j generalizing g with
  | zero =>
    change g = f at h
    subst g
    rw [pow_zero, one_smul]
  | succ j ih =>
    obtain ⟨w,hfw,hwg⟩ := h
    have hw : Good (s+1) w := by
      obtain ⟨T,hT,hu,hi,h0,hl,_⟩ := hwg
      have he : w = fun x => T 1 (x,0) := funext fun x => (h0 1 x).symm
      rw [he]
      exact ⟨(hT 1).comp (continuous_id.prodMk continuous_const),fun x => hu 1 _,
        fun a x => hi 1 a x 0,fun x hx => hl 1 x (Nat.le_of_lt_succ hx) 0⟩
    obtain ⟨_,F,hF,hap,u,hu,hug⟩ := pull_step side hw hwg
    calc
      cls (pull side g hg) = p • cls (pull side w hw) := copies hd F hF hap u hu hug
      _ = (p^(j+1)) • cls (pull side f hf) := by rw [ih hw hfw, pow_succ', mul_smul]

theorem powers (hs : s+1 < k) (hk : k ≤ m) (hj : j ≤ m-k)
    (hN : m < N) (hd : m+1 < 4*n) (hf : Good k f) :
    letI := addition p N m n s hd
    ∃ g, ∃ hg : Good (k+j) g, ∀ side : Bool,
      cls (pull side g (weaken (show s < k+j by omega) hg)) =
        (p^j) • cls (pull side f (weaken (show s < k by omega) hf)) := by
  obtain ⟨g,hg,h⟩ := LensTransfer43.powers hs hk hj hN hd hf
  exact ⟨g,hg,fun side => steps hd side _ _ h⟩

#print axioms steps
#print axioms powers

end GrossCrossings.Directional.LensClassPower44
