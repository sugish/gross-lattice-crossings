import Mathlib.Data.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing the first minima at complementary divisors

For C = [[a,u],[u,b]], rotate adj(C) counterclockwise and divide by r.
If rs = det C, this map takes the congruence lattice at r to that at s.
The reverse map recovers the negative of the original point. All lengths
here are sup norms, and all calculations use integers.
-/

namespace GrossCrossings.Directional.TwinMinima

abbrev V := ℤ × ℤ

def mem (a b u r : ℤ) (v : V) : Prop :=
  r ∣ b*v.1-u*v.2 ∧ r ∣ a*v.2-u*v.1

def size (v : V) : ℤ := max |v.1| |v.2|

def dual (a b u r : ℤ) (v : V) : V :=
  ((u*v.1-a*v.2)/r, (b*v.1-u*v.2)/r)

def IsMinimum (a b u r L : ℤ) : Prop :=
  (∃ v : V, mem a b u r v ∧ v ≠ 0 ∧ size v = L) ∧
    ∀ v : V, mem a b u r v → v ≠ 0 → L ≤ size v

variable {a b u r s R L L' : ℤ} {v w : V}

theorem size_nonneg (v : V) : 0 ≤ size v := (abs_nonneg _).trans (le_max_left _ _)

theorem size_pos (hv : v ≠ 0) : 0 < size v := by
  by_contra! h
  have h₁ := (le_max_left |v.1| |v.2|).trans h
  have h₂ := (le_max_right |v.1| |v.2|).trans h
  exact hv (Prod.ext (by simpa using h₁) (by simpa using h₂))

theorem minimum_pos (h : IsMinimum a b u r L) : 0 < L := by
  obtain ⟨v,_,hv,rfl⟩ := h.1
  exact size_pos hv

theorem exists_minimum (a b u : ℤ) (hr : 0 < r) : ∃ L, IsMinimum a b u r L := by
  classical
  let P (n : ℕ) := ∃ v : V, mem a b u r v ∧ v ≠ 0 ∧ size v = n
  have hP : ∃ n, P n := by
    have hm : mem a b u r (r,0) := by simp [mem,dvd_mul_left]
    have hn : (r,0) ≠ (0 : V) := fun he => hr.ne' (congrArg Prod.fst he)
    exact ⟨(size (r,0)).toNat,(r,0),hm,hn,(Int.toNat_of_nonneg (size_nonneg _)).symm⟩
  refine ⟨Nat.find hP, Nat.find_spec hP, ?_⟩
  intro v hv hn
  have he := Int.toNat_of_nonneg (size_nonneg v)
  have hle : Nat.find hP ≤ (size v).toNat := Nat.find_min' hP ⟨v,hv,hn,he.symm⟩
  omega

/-- The integer division in dual is exact on the indicated lattice. -/
theorem dual_spec (hv : mem a b u r v) :
    r * (dual a b u r v).1 = u*v.1-a*v.2 ∧
    r * (dual a b u r v).2 = b*v.1-u*v.2 := by
  have h₁ : r ∣ u*v.1-a*v.2 := by rw [← neg_sub]; exact dvd_neg.mpr hv.2
  exact ⟨(mul_comm _ _).trans (Int.ediv_mul_cancel h₁),
    (mul_comm _ _).trans (Int.ediv_mul_cancel hv.1)⟩

private theorem reverse_coords (hr : 0 < r) (hD : r*s = a*b-u^2)
    (hw : r*w.1 = u*v.1-a*v.2 ∧ r*w.2 = b*v.1-u*v.2) :
    u*w.1-a*w.2 = s * (-v.1) ∧ b*w.1-u*w.2 = s * (-v.2) := by
  constructor
  · apply mul_left_cancel₀ hr.ne'
    linear_combination u * hw.1 - a * hw.2 + v.1 * hD
  · apply mul_left_cancel₀ hr.ne'
    linear_combination b * hw.1 - u * hw.2 + v.2 * hD

theorem dual_mem (hr : 0 < r) (hD : r*s = a*b-u^2)
    (hv : mem a b u r v) : mem a b u s (dual a b u r v) := by
  obtain ⟨h₁,h₂⟩ := reverse_coords hr hD (dual_spec hv)
  exact ⟨⟨-v.2,h₂⟩,⟨v.1,by linear_combination -h₁⟩⟩

/-- Rotation twice changes the sign. In particular the inverse is minus dual. -/
theorem dual_dual (hr : 0 < r) (hs : 0 < s) (hD : r*s = a*b-u^2)
    (hv : mem a b u r v) : dual a b u s (dual a b u r v) = -v := by
  obtain ⟨h₁,h₂⟩ := reverse_coords hr hD (dual_spec hv)
  obtain ⟨he,hf⟩ := dual_spec (dual_mem hr hD hv)
  exact Prod.ext (mul_left_cancel₀ hs.ne' (he.trans h₁)) (mul_left_cancel₀ hs.ne' (hf.trans h₂))

theorem dual_ne_zero (hr : 0 < r) (hs : 0 < s) (hD : r*s = a*b-u^2)
    (hv : mem a b u r v) (hn : v ≠ 0) : dual a b u r v ≠ 0 := by
  intro he
  have hh := dual_dual hr hs hD hv
  rw [he] at hh
  have h0 : dual a b u s 0 = 0 := by
    change dual a b u s (0,0) = (0,0)
    simp [dual]
  exact hn (neg_eq_zero.mp (hh.symm.trans h0))

private theorem row_bound {c d x y z M : ℤ} (hr : 0 < r)
    (hrow : |c|+|d| ≤ 2*R) (hz : r*z = c*x-d*y)
    (hx : |x| ≤ M) (hy : |y| ≤ M) :
    r * |z| ≤ 2*R*M := by
  calc
    _ = |r*z| := by rw [abs_mul,abs_of_pos hr]
    _ = |c*x+ -(d*y)| := by rw [hz,sub_eq_add_neg]
    _ ≤ |c*x|+|-(d*y)| := abs_add_le _ _
    _ = |c| * |x|+|d| * |y| := by rw [abs_neg,abs_mul,abs_mul]
    _ ≤ |c| * M+|d| * M := add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    _ = (|c|+|d|)*M := by ring
    _ ≤ 2*R*M := mul_le_mul_of_nonneg_right hrow ((abs_nonneg x).trans hx)

/-- The pointwise upper bound uses only the two row sums. -/
theorem dual_size (hr : 0 < r) (ha : |a|+|u| ≤ 2*R) (hb : |b|+|u| ≤ 2*R)
    (hv : mem a b u r v) : r * size (dual a b u r v) ≤ 2*R*size v := by
  have hx : |v.1| ≤ size v := le_max_left _ _
  have hy : |v.2| ≤ size v := le_max_right _ _
  obtain ⟨h₁,h₂⟩ := dual_spec hv
  rcases le_total |(dual a b u r v).1| |(dual a b u r v).2| with h|h
  · rw [size,max_eq_right h]
    exact row_bound hr hb h₂ hx hy
  rw [size,max_eq_left h]
  exact row_bound hr (by rw [add_comm]; exact ha) h₁ hx hy

/-- Every nonzero point in the complementary lattice sees the other minimum. -/
theorem transfer (hr : 0 < r) (hs : 0 < s) (hD : r*s = a*b-u^2)
    (ha : |a|+|u| ≤ 2*R) (hb : |b|+|u| ≤ 2*R)
    (hL : IsMinimum a b u r L) (hw : mem a b u s w) (hn : w ≠ 0) :
    s*L ≤ 2*R*size w := by
  have hd : s*r = a*b-u^2 := (mul_comm _ _).trans hD
  have hl := hL.2 _ (dual_mem hs hd hw) (dual_ne_zero hs hr hd hw hn)
  exact (mul_le_mul_of_nonneg_left hl hs.le).trans (dual_size hs ha hb hw)

theorem raw_comparison (hr : 0 < r) (hs : 0 < s) (hD : r*s = a*b-u^2)
    (ha : |a|+|u| ≤ 2*R) (hb : |b|+|u| ≤ 2*R)
    (hL : IsMinimum a b u r L) (hL' : IsMinimum a b u s L') :
    s*L ≤ 2*R*L' ∧ r*L' ≤ 2*R*L := by
  obtain ⟨v,hv,hv',hvL⟩ := hL.1
  obtain ⟨w,hw,hw',hwL⟩ := hL'.1
  constructor
  · rw [← hwL]
    exact transfer hr hs hD ha hb hL hw hw'
  rw [← hvL]
  exact transfer hs hr ((mul_comm _ _).trans hD) ha hb hL' hv hv'

private theorem cancel_bound (hR : 0 < R) (hr : 0 < r) (hL : 0 < L)
    (hdet : R^2 ≤ 2*(r*s)) (h : s*L ≤ 2*R*L') : R*L ≤ 4*r*L' := by
  apply le_of_mul_le_mul_left _ hR
  calc
    R*(R*L) = R^2*L := by ring
    _ ≤ 2*(r*s)*L := mul_le_mul_of_nonneg_right hdet hL.le
    _ = 2*r*(s*L) := by ring
    _ ≤ 2*r*(2*R*L') := mul_le_mul_of_nonneg_left h (by positivity)
    _ = R*(4*r*L') := by ring

/-- Uniform comparison at complementary factors, assuming 2 det C ≥ R². -/
theorem compare (hr : 0 < r) (hs : 0 < s) (hR : 0 < R) (hD : r*s = a*b-u^2)
    (ha : |a|+|u| ≤ 2*R) (hb : |b|+|u| ≤ 2*R)
    (hdet : R^2 ≤ 2*(a*b-u^2))
    (hL : IsMinimum a b u r L) (hL' : IsMinimum a b u s L') :
    R*L ≤ 4*r*L' ∧ R*L' ≤ 4*s*L := by
  obtain ⟨h₁,h₂⟩ := raw_comparison hr hs hD ha hb hL hL'
  rw [← hD] at hdet
  exact ⟨cancel_bound hR hr (minimum_pos hL) hdet h₁,
    cancel_bound hR hs (minimum_pos hL') (by rwa [mul_comm s r]) h₂⟩

end GrossCrossings.Directional.TwinMinima
