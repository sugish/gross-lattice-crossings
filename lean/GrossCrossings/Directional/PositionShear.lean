import Mathlib.Data.Int.ModEq
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer witnesses for the shifted lattice

Arithmetic and shear identities in Sections 3, 4 and 6 of
`paper/gross-minima/positions-v21.md`. The analytic estimates are on paper.
-/

namespace GrossCrossings.Directional.Position

abbrev Vec (A : Type) := A × A

section Ring
variable {A : Type} [CommRing A]

def block (a b u : A) (x : Vec A) : Vec A :=
  (a*x.1+u*x.2, u*x.1+b*x.2)

def adj (a b u : A) (x : Vec A) : Vec A :=
  (b*x.1-u*x.2, a*x.2-u*x.1)

def shear (a b u z : A) (x k : Vec A) : Vec A :=
  (k.1+z*(adj a b u x).1,k.2+z*(adj a b u x).2)

def alt (x k y l : Vec A) : A :=
  x.1*l.1 + x.2*l.2 - y.1*k.1 - y.2*k.2

/-- A real shift of the quadratic phase preserves the alternating pairing. -/
theorem alt_shear (a b u z : A) (x k y l : Vec A) :
    alt x (shear a b u z x k) y (shear a b u z y l) = alt x k y l := by
  unfold alt shear adj
  ring

/-- The size estimate for the auxiliary vector is independent of the shear
once the frequency and second coordinate have been shifted together. -/
theorem shifted_residual (a b u t z : A) (x k : Vec A) :
    block a b u (shear a b u z x k) - (t+z*(a*b-u^2)) • x =
      block a b u k - t • x := by
  ext <;> simp [block,shear,adj] <;> ring

theorem same_gap {D D' d r : A} (h : D-D' = d*r) (a j : A) :
    a*D' - (j-a*r)*d = a*D-j*d := by
  rw [show D = D'+d*r from (sub_eq_iff_eq_add.mp h).trans (add_comm ..)]
  ring

end Ring

/-- Integer lattice used before and after the real shear. -/
def Member (a b u f d : ℤ) (x k : Vec ℤ) : Prop :=
  k.1 ≡ f*(adj a b u x).1 [ZMOD d] ∧
  k.2 ≡ f*(adj a b u x).2 [ZMOD d]

variable {a b u f d : ℤ} {x k y l : Vec ℤ}

theorem Member.lift (h : Member a b u f d x k) :
    ∃ n : Vec ℤ, k = f • adj a b u x + d • n := by
  obtain ⟨s,hs⟩ := Int.modEq_iff_dvd.mp h.1
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp h.2
  refine ⟨(-s,-t), Prod.ext ?_ ?_⟩
  · change k.1 = f*(adj a b u x).1 + d*(-s)
    linarith only [hs]
  · change k.2 = f*(adj a b u x).2 + d*(-t)
    linarith only [ht]

theorem Member.alt_dvd (h : Member a b u f d x k) (h' : Member a b u f d y l) :
    d ∣ alt x k y l := by
  obtain ⟨n,rfl⟩ := h.lift
  obtain ⟨m,rfl⟩ := h'.lift
  refine ⟨alt x n y m, ?_⟩
  simp [alt,adj]
  ring

theorem Member.alt_zero (h : Member a b u f d x k) (h' : Member a b u f d y l)
    (hs : |alt x k y l| < d) : alt x k y l = 0 := by
  by_contra hn
  have hd : d ∣ |alt x k y l| := by
    rcases le_total 0 (alt x k y l) with he | he
    · rw [abs_of_nonneg he]
      exact h.alt_dvd h'
    · rw [abs_of_nonpos he]
      exact dvd_neg.mpr (h.alt_dvd h')
  exact (not_le.mpr hs) (Int.le_of_dvd (abs_pos.mpr hn) hd)

/-- Equations (10) and (20), retaining a non-unit gap and all its lifts. -/
theorem Member.witness (h : Member a b u f d x k) (j : ℤ) :
    ∃ r n : Vec ℤ, r = j • x + block a b u n ∧
      block a b u k = (f*(a*b-u^2)-j*d) • x + d • r := by
  obtain ⟨n,rfl⟩ := h.lift
  refine ⟨j • x + block a b u n,n,rfl,?_⟩
  ext <;> simp [adj,block] <;> ring

def wedge (x y : Vec ℤ) : ℤ := x.1*y.2-x.2*y.1

theorem witness_divisor {t : ℤ} {r : Vec ℤ}
    (h : block a b u k = t • x + d • r) :
    wedge r (block a b u k) = t * wedge r x := by
  rw [h]
  simp [wedge]
  ring

theorem independent_witness {t : ℤ} {r : Vec ℤ}
    (h : block a b u k = t • x + d • r) (hn : wedge r (block a b u k) ≠ 0) :
    t ∣ wedge r (block a b u k) ∧ wedge r x ≠ 0 := by
  rw [witness_divisor h] at hn ⊢
  exact ⟨dvd_mul_right ..,right_ne_zero_of_mul hn⟩

/-- Equation (18). Primitive directions give a primitive coefficient triple,
including when the middle coefficient vanishes. -/
theorem primitive_coefficients {i j p q : ℤ} (h : IsCoprime i j) (h' : IsCoprime p q) :
    ∃ A B C : ℤ, A*(i*q)+B*(j*p)+C*(j*q-i*p) = 1 := by
  obtain ⟨x,y,hx⟩ := h
  obtain ⟨z,w,hz⟩ := h'
  let L := (x*w)*(i*q)+(y*z)*(j*p)
  let K := (x*z)*(i*p)+(y*w)*(j*q)
  have he : L+K = 1 := by
    calc
      _ = (x*i+y*j)*(z*p+w*q) := by unfold L K; ring
      _ = 1 := by rw [hx,hz,one_mul]
  refine ⟨(L+2*K)*(x*w)+(x*z+y*w)^2*(j*p),
    (L+2*K)*(y*z), (y*w)^2*(j*q)-(x*z)^2*(i*p),?_⟩
  calc
    _ = (L+K)^2 := by unfold L K; ring
    _ = 1 := by rw [he,one_pow]

/-- The cross determinant controls the gap between two fractions around j/D. -/
theorem farey_separation {a' d' j D : ℤ} (h : a*d' ≠ a'*d)
    (hd : 0 < d) (hd' : 0 < d') (hD : 0 < D) :
    D ≤ |a*D-j*d| * d' + |a'*D-j*d'| * d := by
  have hp : 1 ≤ |a*d'-a'*d| := by
    have := abs_pos.mpr (sub_ne_zero.mpr h)
    omega
  calc
    _ ≤ |a*d'-a'*d| * D := by simpa using mul_le_mul_of_nonneg_right hp hD.le
    _ = |(a*D-j*d)*d' - (a'*D-j*d')*d| := by
      rw [← abs_of_pos hD, ← abs_mul]
      simp only [abs_of_pos hD]
      congr 1
      ring
    _ ≤ _ := by
      simpa only [abs_mul,abs_of_pos hd,abs_of_pos hd'] using
        abs_sub ((a*D-j*d)*d') ((a'*D-j*d')*d)

end GrossCrossings.Directional.Position
