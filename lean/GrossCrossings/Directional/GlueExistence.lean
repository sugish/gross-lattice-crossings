import GrossCrossings.Directional.GlueBridge
import Mathlib.Data.Int.GCD

/-!
# From a reduced binary form to the two completions

A representation of -1 modulo 24 suffices. Dividing the representing
vector by its content preserves the residue. Bézout then provides the
integral basis in which the glue construction is performed.
-/

open Matrix
namespace GrossCrossings.Directional.Glue

variable {a b c p : ℤ}

set_option maxHeartbeats 1500000 in
private theorem remove_square {d m : ℤ} (h : d^2*m % 24 = 23) : m % 24 = 23 := by
  have check : ∀ i j : Fin 24, ((i.val : ℤ)^2 * j.val) % 24 = 23 → (j.val : ℤ) = 23 := by
    decide +kernel
  let i : Fin 24 := ⟨(d%24).toNat, by omega⟩
  let j : Fin 24 := ⟨(m%24).toNat, by omega⟩
  have hi : d ≡ (i.val : ℤ) [ZMOD 24] := by
    change d % 24 = ((d%24).toNat : ℤ) % 24
    omega
  have hj : m ≡ (j.val : ℤ) [ZMOD 24] := by
    change m % 24 = ((m%24).toNat : ℤ) % 24
    omega
  have he : d^2*m % 24 = ((i.val : ℤ)^2*j.val) % 24 := (hi.pow 2).mul hj
  have hj' := check i j (he.symm.trans h)
  change m % 24 = (j.val : ℤ) % 24 at hj
  omega

/-- A primitive representation in an oriented basis, without any
primitivity hypothesis on the original representation. -/
theorem residue_basis (hrep : ∃ x y : ℤ, binaryNorm a b c x y % 24 = 23) :
    ∃ u v w t : ℤ, u*t-v*w = 1 ∧ binaryNorm a b c u w % 24 = 23 := by
  obtain ⟨x,y,hxy⟩ := hrep
  let d : ℤ := Int.gcd x y
  obtain ⟨u,hu⟩ : d ∣ x := Int.gcd_dvd_left x y
  obtain ⟨w,hw⟩ : d ∣ y := Int.gcd_dvd_right x y
  have scaled : binaryNorm a b c x y = d^2*binaryNorm a b c u w := by
    rw [hu,hw]
    unfold binaryNorm
    ring
  rw [scaled] at hxy
  have hd : d ≠ 0 := by
    intro h
    rw [h] at hxy
    norm_num at hxy
  let A := Int.gcdA x y
  let B := Int.gcdB x y
  have bezout : d = x*A+y*B := Int.gcd_eq_gcd_ab x y
  rw [hu,hw] at bezout
  refine ⟨u,-B,w,A,?_,remove_square hxy⟩
  apply mul_left_cancel₀ hd
  linarith only [bezout]

/-- The reciprocal change of basis witnesses reduction in the glue coordinates. -/
theorem rebase (hr : 2*|b| ≤ a) (hac : a ≤ c) (ha : 192 ≤ a)
    (hd : a*c-b^2 = 24*p) (hrep : ∃ x y : ℤ, binaryNorm a b c x y % 24 = 23) :
    ∃ N S r : ℤ, n N*s S r-r^2 = 24*p ∧ ReducedBasis N S r := by
  obtain ⟨u,v,w,t,hu,h₁⟩ := residue_basis hrep
  let A := binaryNorm a b c u w
  let C := binaryNorm a b c v t
  let r := a*u*v + b*(u*t+v*w) + c*w*t
  have hdet : A*C-r^2 = 24*p := by
    calc
      _ = (a*c-b^2)*(u*t-v*w)^2 := by unfold A C r binaryNorm; ring
      _ = 24*p := by rw [hd,hu]; ring
  let N := (A+1)/24
  let S := N*C-p
  have hn : n N = A := by
    change A % 24 = 23 at h₁
    unfold n N
    omega
  have hs : s S r = C := by
    rw [← hn] at hdet
    unfold n at hdet
    unfold s S
    linarith only [hdet]
  have forward (i j : ℤ) :
      binary N S r i j = binaryNorm a b c (u*i+v*j) (w*i+t*j) := by
    rw [binary,hn,hs]
    unfold A C r binaryNorm
    ring
  refine ⟨N,S,r,?_,a,b,c,t,-v,-w,u,ha,hr,hac,?_,?_⟩
  · rw [hn,hs,hdet]
  · linarith only [hu]
  · intro x y
    rw [forward]
    have hx : u*(t*x+-v*y)+v*(-w*x+u*y) = x := by
      linarith only [congrArg (fun q : ℤ => q*x) hu]
    have hy : w*(t*x+-v*y)+t*(-w*x+u*y) = y := by
      linarith only [congrArg (fun q : ℤ => q*y) hu]
    rw [hx,hy]

/-- Given the binary form, construct two even polar matrices of determinant
2p with inequivalent adjugates and identical shells below p/6. -/
theorem from_reduced (hp : Prime p) (hr : 2*|b| ≤ a) (hac : a ≤ c) (ha : 192 ≤ a)
    (hd : a*c-b^2 = 24*p) (hrep : ∃ x y : ℤ, binaryNorm a b c x y % 24 = 23) :
    ∃ N S r : ℤ, (one N S r).det = 2*p ∧ (five N S r).det = 2*p ∧
      (¬ ∃ Q : Mat, (five N S r).adjugate = Qᵀ * (one N S r).adjugate * Q) ∧
      ∀ m : ℤ, 6*m < p → ∀ x y z : ℤ,
        value (one N S r).adjugate x y z = m ↔ value (five N S r).adjugate x y z = m := by
  obtain ⟨N,S,r,hD,hred⟩ := rebase hr hac ha hd hrep
  exact ⟨N,S,r,reduced_pair hp hD hred⟩

end GrossCrossings.Directional.Glue
