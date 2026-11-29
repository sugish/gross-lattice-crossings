import GrossCrossings.Orders
import GrossCrossings.Residues
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Integrality of the norm and its four pairings characterizes the Clifford lattice
in the two progressions. Pairings use the polarization of the norm with no factor of two. -/

namespace GrossCrossings.Maximality

variable {R : Type*} [CommRing R]

/-- Reduced norm in the Clifford basis \(1,I,J,K\). -/
def normForm (c u v s x y z : R) : R :=
  s^2 + s*(u*x + v*y + z) + 4*c*x^2 + c*y^2 + 4*z^2 +
  (u*v-c)*x*y + (v-u)*y*z + (u-4*v)*x*z

def pairing0 (u v s x y z : R) : R := 2*s + u*x + v*y + z
def pairing1 (c u v s x y z : R) : R :=
  u*s + 8*c*x + (u*v-c)*y + (u-4*v)*z
def pairing2 (c u v s x y z : R) : R :=
  v*s + (u*v-c)*x + 2*c*y + (v-u)*z
def pairing3 (u v s x y z : R) : R := s + (u-4*v)*x + (v-u)*y + 8*z

private def projU (u v s x y : R) : R :=
  15*s + (7*u+4*v)*x + (7*v+u)*y
private def projV (u v x y z : R) : R :=
  15*z + (u-8*v)*x + (v-2*u)*y

private theorem decomposition (c u v s x y z : R) :
    225*normForm c u v s x y z =
    (projU u v s x y)^2 + projU u v s x y * projV u v x y z +
    4*(projV u v x y z)^2 + 15*(15*c-u^2-4*v^2+u*v)*(4*x^2-x*y+y^2) := by
  unfold normForm projU projV
  ring

/-- The only vector in the trace dual divided by \(p\) whose norm is still integral
has four integral coordinates. Written after clearing that denominator. -/
theorem p_saturation {p : ℕ} [Fact p.Prime] (hp : 15 < p)
    (hn : ¬ IsSquare (-15 : ZMod p)) (c u v s x y z : ℤ)
    (hd : 15*c-u^2-4*v^2+u*v = (p : ℤ))
    (h0 : (p : ℤ) ∣ pairing0 u v s x y z)
    (h3 : (p : ℤ) ∣ pairing3 u v s x y z)
    (hN : (p : ℤ)^2 ∣ normForm c u v s x y z) :
    (p : ℤ) ∣ s ∧ (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y ∧ (p : ℤ) ∣ z := by
  have hU : (p : ℤ) ∣ projU u v s x y := by
    have he : projU u v s x y = 8*pairing0 u v s x y z - pairing3 u v s x y z := by
      unfold projU pairing0 pairing3
      ring
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right h0 8) h3
  have hV : (p : ℤ) ∣ projV u v x y z := by
    have he : projV u v x y z = 2*pairing3 u v s x y z - pairing0 u v s x y z := by
      unfold projV pairing0 pairing3
      ring
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right h3 2) h0
  obtain ⟨A, hA⟩ := hU
  obtain ⟨B, hB⟩ := hV
  obtain ⟨n, hn'⟩ := hN
  have hid := decomposition c u v s x y z
  rw [hd, hn', hA, hB] at hid
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hW : (p : ℤ) ∣ 15*(4*x^2-x*y+y^2) := by
    refine ⟨225*n-A^2-A*B-4*B^2, ?_⟩
    apply mul_left_cancel₀ hp0
    linear_combination -hid
  have h15 : (15 : ZMod p) ≠ 0 := by
    have h := (ZMod.natCast_eq_zero_iff 15 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
    exact_mod_cast h
  have hmod := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hW
  push_cast at hmod
  have hq := (mul_eq_zero.mp hmod).resolve_left h15
  have hh : (-(y : ZMod p))^2 + (-(y : ZMod p))*(x : ZMod p) + 4*(x : ZMod p)^2 = 0 := by
    linear_combination hq
  obtain ⟨hy', hx⟩ := binaryNorm_zero hn hh
  have hy : (y : ZMod p) = 0 := neg_eq_zero.mp hy'
  have hS := congrArg (fun t : ℤ => (t : ZMod p)) hA
  have hZ := congrArg (fun t : ℤ => (t : ZMod p)) hB
  simp only [projU, projV] at hS hZ
  push_cast at hS hZ
  simp [hx, hy] at hS hZ
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (hS.resolve_left h15),
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hx, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hy,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (hZ.resolve_left h15)⟩

/-- A rational number lies in the image of the integers. -/
def IntegralCoord (t : ℚ) : Prop := ∃ n : ℤ, (n : ℚ) = t

private theorem coord_of_scaled {p : ℕ} [Fact p.Prime] {n : ℤ} {s : ℚ}
    (h : (n : ℚ) = p*s) (hd : (p : ℤ) ∣ n) : IntegralCoord s := by
  obtain ⟨m, rfl⟩ := hd
  refine ⟨m, ?_⟩
  push_cast at h
  exact mul_left_cancel₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : ℚ) ≠ 0) h

/-- Every rational point with integral norm and integral pairings with the four
Clifford basis elements already has integral coordinates. -/
theorem coordinates_integral {p : ℕ} [Fact p.Prime] (hp : 15 < p)
    (hn : ¬ IsSquare (-15 : ZMod p)) (c u v : ℤ)
    (hd : 15*c-u^2-4*v^2+u*v = (p : ℤ)) (s x y z : ℚ)
    (hN : IntegralCoord (normForm c u v s x y z))
    (h0 : IntegralCoord (pairing0 u v s x y z))
    (h1 : IntegralCoord (pairing1 c u v s x y z))
    (h2 : IntegralCoord (pairing2 c u v s x y z))
    (h3 : IntegralCoord (pairing3 u v s x y z)) :
    IntegralCoord s ∧ IntegralCoord x ∧ IntegralCoord y ∧ IntegralCoord z := by
  obtain ⟨n, hn'⟩ := hN
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := h1
  obtain ⟨d, hd'⟩ := h2
  obtain ⟨e, he⟩ := h3
  let S : ℤ := (8*c+2*u*v)*a-(u+v)*b-(u+4*v)*d-(u*v+c)*e
  let X : ℤ := -(u+v)*a+2*b+d+v*e
  let Y : ℤ := -(u+4*v)*a+b+8*d+u*e
  let Z : ℤ := -(u*v+c)*a+v*b+u*d+2*c*e
  have hpQ : (p : ℚ) = 15*c-u^2-4*v^2+u*v := by exact_mod_cast hd.symm
  have hS : (S : ℚ) = p*s := by
    dsimp [S]
    push_cast
    rw [ha, hb, hd', he, hpQ]
    unfold pairing0 pairing1 pairing2 pairing3
    ring
  have hX : (X : ℚ) = p*x := by
    dsimp [X]
    push_cast
    rw [ha, hb, hd', he, hpQ]
    unfold pairing0 pairing1 pairing2 pairing3
    ring
  have hY : (Y : ℚ) = p*y := by
    dsimp [Y]
    push_cast
    rw [ha, hb, hd', he, hpQ]
    unfold pairing0 pairing1 pairing2 pairing3
    ring
  have hZ : (Z : ℚ) = p*z := by
    dsimp [Z]
    push_cast
    rw [ha, hb, hd', he, hpQ]
    unfold pairing0 pairing1 pairing2 pairing3
    ring
  have haQ : (pairing0 u v S X Y Z : ℤ) = (p : ℤ)*a := by
    apply Int.cast_injective (α := ℚ)
    unfold pairing0
    push_cast
    rw [hS, hX, hY, hZ, ha]
    unfold pairing0
    ring
  have heQ : (pairing3 u v S X Y Z : ℤ) = (p : ℤ)*e := by
    apply Int.cast_injective (α := ℚ)
    unfold pairing3
    push_cast
    rw [hS, hX, hY, hZ, he]
    unfold pairing3
    ring
  have hnQ : (normForm c u v S X Y Z : ℤ) = (p : ℤ)^2*n := by
    apply Int.cast_injective (α := ℚ)
    unfold normForm
    push_cast
    rw [hS, hX, hY, hZ, hn']
    unfold normForm
    ring
  obtain ⟨hs, hx, hy, hz⟩ := p_saturation hp hn c u v S X Y Z hd
    ⟨a, haQ⟩ ⟨e, heQ⟩ ⟨n, hnQ⟩
  exact ⟨coord_of_scaled hS hs, coord_of_scaled hX hx, coord_of_scaled hY hy,
    coord_of_scaled hZ hz⟩

/-- Rational coordinates in the distinguished basis \(1,I,J,K\). -/
abbrev Coordinates := Fin 4 → ℚ

def integralLattice : AddSubgroup Coordinates where
  carrier := {q | ∀ i, IntegralCoord (q i)}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    intro a b ha hb i
    obtain ⟨x, hx⟩ := ha i
    obtain ⟨y, hy⟩ := hb i
    exact ⟨x+y, by simp [hx, hy]⟩
  neg_mem' := by
    intro a ha i
    obtain ⟨x, hx⟩ := ha i
    exact ⟨-x, by simp [hx]⟩

/-- The norm polynomial on the rational ambient space. -/
def rationalNorm (c u v : ℤ) (q : Coordinates) : ℚ :=
  normForm c u v (q 0) (q 1) (q 2) (q 3)

def embed (a : Orders.Elem) : Coordinates := ![↑a.s, ↑a.i, ↑a.j, ↑a.k]

theorem norm_embed (c u v : ℤ) (a : Orders.Elem) :
    rationalNorm c u v (embed a) = (Orders.norm c u v a : ℚ) := by
  simp [rationalNorm, normForm, embed, Orders.norm]

theorem integralLattice_eq_range : (integralLattice : Set Coordinates) = Set.range embed := by
  ext q
  constructor
  · intro h
    change ∀ i, IntegralCoord (q i) at h
    obtain ⟨s, hs⟩ := h 0
    obtain ⟨x, hx⟩ := h 1
    obtain ⟨y, hy⟩ := h 2
    obtain ⟨z, hz⟩ := h 3
    refine ⟨⟨s,x,y,z⟩, ?_⟩
    funext i
    fin_cases i <;> assumption
  · rintro ⟨a, rfl⟩
    intro i
    fin_cases i
    · exact ⟨a.s, rfl⟩
    · exact ⟨a.i, rfl⟩
    · exact ⟨a.j, rfl⟩
    · exact ⟨a.k, rfl⟩

private theorem integral_diff (a b : ℚ) (n : ℤ) (ha : IntegralCoord a) (hb : IntegralCoord b) :
    IntegralCoord (a-b-n) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x-y-n, by simp⟩

private def unitVector (j : Fin 4) : Coordinates := fun i => if i = j then 1 else 0

/-- Maximality among *all* additive subgroups of the rational quaternion space
with integral reduced norm. In particular this applies to an integral overorder
by taking its additive group. -/
theorem maximal_integral_lattice {p : ℕ} [Fact p.Prime] (hp : 15 < p)
    (hn : ¬ IsSquare (-15 : ZMod p)) (c u v : ℤ)
    (hd : Orders.redDisc c u v = (p : ℤ)) (A : AddSubgroup Coordinates)
    (hA : integralLattice ≤ A) (hN : ∀ q ∈ A, IntegralCoord (rationalNorm c u v q)) :
    A = integralLattice := by
  apply le_antisymm _ hA
  intro q hq
  have ht (j : Fin 4) : IntegralCoord (rationalNorm c u v (q+unitVector j)) := by
    apply hN _ (A.add_mem hq (hA ?_))
    intro i
    by_cases h : i = j
    · exact ⟨1, by simp [unitVector, h]⟩
    · exact ⟨0, by simp [unitVector, h]⟩
  have hqN := hN _ hq
  have h0 := integral_diff _ _ 1 (ht 0) hqN
  have h1 := integral_diff _ _ (4*c) (ht 1) hqN
  have h2 := integral_diff _ _ c (ht 2) hqN
  have h3 := integral_diff _ _ 4 (ht 3) hqN
  simp [rationalNorm, unitVector] at h0 h1 h2 h3
  have hr := coordinates_integral hp hn c u v hd (q 0) (q 1) (q 2) (q 3) hqN
  have hcoords : IntegralCoord (q 0) ∧ IntegralCoord (q 1) ∧
      IntegralCoord (q 2) ∧ IntegralCoord (q 3) := by
    apply hr
    · convert h0 using 1
      unfold normForm pairing0
      ring
    · convert h1 using 1
      unfold normForm pairing1
      ring
    · convert h2 using 1
      unfold normForm pairing2
      ring
    · convert h3 using 1
      unfold normForm pairing3
      ring
  obtain ⟨hs, hx, hy, hz⟩ := hcoords
  intro i
  fin_cases i <;> assumption

theorem maximal_in_families {p : ℕ} (hp : p.Prime) (hs : 59 ≤ p)
    (hr : p % 15 = 11 ∨ p % 15 = 14) (c u v : ℤ) (hd : Orders.redDisc c u v = (p : ℤ))
    (A : AddSubgroup Coordinates) (hA : integralLattice ≤ A)
    (hN : ∀ q ∈ A, IntegralCoord (rationalNorm c u v q)) : A = integralLattice := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact maximal_integral_lattice (by omega) (negFifteen_nonsquare hp hs hr) c u v hd A hA hN

end GrossCrossings.Maximality
