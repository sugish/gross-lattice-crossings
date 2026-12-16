import GrossCrossings.Directional.CommonGlue
import GrossCrossings.Directional.BinaryRigid

/-!
# Applying binary reduction to the two glue completions

The initial basis has n = -1 modulo 24. Reduction can lose this congruence,
so the basis change is kept explicit. A weakly reduced form with minimum
at least 192 supplies both the short vectors and the rigidity needed in
the original basis. Existence of suitable binary classes is a separate step.
-/

open Matrix
namespace GrossCrossings.Directional.Glue

variable {N S r p a b c u v w t : ℤ}

/-- The columns (u,w), (v,t) form an oriented basis. -/
def ReducedBasis (N S r : ℤ) : Prop :=
  ∃ a b c u v w t : ℤ, 192 ≤ a ∧ 2*|b| ≤ a ∧ a ≤ c ∧ u*t-v*w = 1 ∧
    ∀ x y : ℤ, binary N S r (u*x+v*y) (w*x+t*y) = binaryNorm a b c x y

private theorem reduced_det (hD : n N * s S r - r^2 = 24*p)
    (hd : u*t-v*w = 1)
    (h : ∀ x y : ℤ, binary N S r (u*x+v*y) (w*x+t*y) = binaryNorm a b c x y) :
    a*c-b^2 = 24*p := by
  have h₁ := h 1 0
  have h₂ := h 0 1
  have h₃ := h 1 1
  unfold binary binaryNorm at h₁ h₂ h₃
  have ha : a = n N*u^2 + 2*r*u*w + s S r*w^2 := by linarith only [h₁]
  have hb : b = n N*u*v + r*(u*t+v*w) + s S r*w*t := by linarith only [h₁,h₂,h₃]
  have hc : c = n N*v^2 + 2*r*v*t + s S r*t^2 := by linarith only [h₂]
  rw [ha,hb,hc]
  calc
    _ = (n N * s S r - r^2)*(u*t-v*w)^2 := by ring
    _ = 24*p := by rw [hd,hD]; ring

private theorem inverse_value (hd : u*t-v*w = 1)
    (h : ∀ x y : ℤ, binary N S r (u*x+v*y) (w*x+t*y) = binaryNorm a b c x y)
    (i j : ℤ) : binary N S r i j = binaryNorm a b c (t*i-v*j) (u*j-w*i) := by
  rw [← h]
  have h₁ : u*(t*i-v*j)+v*(u*j-w*i) = i := by
    linarith only [congrArg (fun q : ℤ => q*i) hd]
  have h₂ : w*(t*i-v*j)+t*(u*j-w*i) = j := by
    linarith only [congrArg (fun q : ℤ => q*j) hd]
  rw [h₁,h₂]

private theorem rigid_original (hb : 0 < |b|) (hr : 2*|b| < a) (hac : a < c)
    (hd : u*t-v*w = 1)
    (h : ∀ x y : ℤ, binary N S r (u*x+v*y) (w*x+t*y) = binaryNorm a b c x y) :
    Rigid N S r := by
  intro A B C D hT
  -- Coordinates of the image of (i,j), now in the reduced basis.
  let X (i j : ℤ) := t*(A*i+B*j)-v*(C*i+D*j)
  let Y (i j : ℤ) := u*(C*i+D*j)-w*(A*i+B*j)
  have hij (i j : ℤ) : binaryNorm a b c (X i j) (Y i j) = binary N S r i j :=
    (inverse_value hd h (A*i+B*j) (C*i+D*j)).symm.trans (hT i j)
  have h₁ : binaryNorm a b c (X u w) (Y u w) = a := by
    rw [hij]
    simpa [binaryNorm] using h 1 0
  have h₂ : binaryNorm a b c (X v t) (Y v t) = c := by
    rw [hij]
    simpa [binaryNorm] using h 0 1
  have h₃ : binaryNorm a b c (X u w+X v t) (Y u w+Y v t) = a+2*b+c := by
    have hX : X u w+X v t = X (u+v) (w+t) := by unfold X; ring
    have hY : Y u w+Y v t = Y (u+v) (w+t) := by unfold Y; ring
    rw [hX,hY,hij]
    simpa [binaryNorm] using h 1 1
  have hcross : a*X u w*X v t + b*(X u w*Y v t+Y u w*X v t) + c*Y u w*Y v t = b := by
    unfold binaryNorm at h₁ h₂ h₃
    linarith only [h₁,h₂,h₃]
  obtain ⟨hs,hc,hb',hd'⟩ := binary_rigid hb hr hac h₁ h₂ hcross
  have hx (i j : ℤ) : A*i+B*j = u*X i j + v*Y i j := by
    unfold X Y
    linarith only [congrArg (fun q : ℤ => q*(A*i+B*j)) hd]
  have hy (i j : ℤ) : C*i+D*j = w*X i j + t*Y i j := by
    unfold X Y
    linarith only [congrArg (fun q : ℤ => q*(C*i+D*j)) hd]
  have hAu := hx u w
  have hAv := hx v t
  have hCu := hy u w
  have hCv := hy v t
  rw [hc] at hAu hCu
  rw [hb',hd'] at hAv hCv
  refine ⟨X u w,hs,?_,?_,?_,?_⟩
  · linarith only [congrArg (fun q : ℤ => q*t) hAu, congrArg (fun q : ℤ => q*w) hAv,
                   congrArg (fun q : ℤ => q*(A-X u w)) hd]
  · linarith only [congrArg (fun q : ℤ => q*u) hAv, congrArg (fun q : ℤ => q*v) hAu,
                   congrArg (fun q : ℤ => q*B) hd]
  · linarith only [congrArg (fun q : ℤ => q*t) hCu, congrArg (fun q : ℤ => q*w) hCv,
                   congrArg (fun q : ℤ => q*C) hd]
  · linarith only [congrArg (fun q : ℤ => q*u) hCv, congrArg (fun q : ℤ => q*v) hCu,
                   congrArg (fun q : ℤ => q*(D-X u w)) hd]

/-- For prime p weak reduction alone gives both geometric inputs. -/
theorem reduced_inputs (hp : Prime p) (hD : n N * s S r - r^2 = 24*p)
    (hred : ReducedBasis N S r) :
    0 < p ∧ 0 < n N ∧ ShortPair N S r p ∧ Rigid N S r := by
  obtain ⟨a,b,c,u,v,w,t,ha,hr,hac,hd,h⟩ := hred
  obtain ⟨hb,hr',hac',hc⟩ := binary_strict hp hr hac (reduced_det hD hd h) ha
  refine ⟨by omega,?_,?_,rigid_original hb hr' hac' hd h⟩
  · have hv : t ≠ 0 ∨ -w ≠ 0 := by
      by_contra! hz
      have hw : w = 0 := by omega
      rw [hz.1,hw] at hd
      simp at hd
    have hn : n N = binaryNorm a b c t (-w) := by
      simpa [binary] using inverse_value hd h 1 0
    by_contra! hle
    have hsmall := binary_shortest hr' hac' hv (show binaryNorm a b c t (-w) ≤ a by omega)
    rw [hsmall.2] at hn
    rcases hsmall.1 with ht | ht <;> rw [ht] at hn <;> simp [binaryNorm] at hn <;> omega
  · refine ⟨u,w,v,t,?_,?_,?_⟩
    · rw [mul_comm w v,hd]
      decide
    · have e : binary N S r u w = a := by simpa [binaryNorm] using h 1 0
      omega
    · have e : binary N S r v t = c := by simpa [binaryNorm] using h 0 1
      omega

theorem reduced_pair (hp : Prime p) (hD : n N * s S r - r^2 = 24*p)
    (hred : ReducedBasis N S r) :
    (one N S r).det = 2*p ∧ (five N S r).det = 2*p ∧
    (¬ ∃ Q : Mat, (five N S r).adjugate = Qᵀ * (one N S r).adjugate * Q) ∧
    ∀ m : ℤ, 6*m < p → ∀ x y z : ℤ,
      value (one N S r).adjugate x y z = m ↔ value (five N S r).adjugate x y z = m := by
  obtain ⟨hP,hn,hshort,hrigid⟩ := reduced_inputs hp hD hred
  obtain ⟨hd₁,hd₅,_⟩ := completions hD
  exact ⟨hd₁,hd₅,inequivalent hP hn hD hshort hrigid, fun _ hm => same_shell hP hn hD hm⟩

end GrossCrossings.Directional.Glue
