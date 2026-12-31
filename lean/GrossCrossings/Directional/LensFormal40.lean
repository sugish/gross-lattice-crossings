import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Tactic.Abel

/-! # Three formal inputs and their primary reduction

The product ring records the first two integral coordinates modulo p. Its
coordinate idempotents satisfy the required power equations. The third
generator is the error, and its image is prescribed independently.
-/

namespace GrossCrossings.Directional.LensFormal40

abbrev A₀ := ℤ × ℤ × ℤ
abbrev R (p : ℕ) := ZMod p × ZMod p

def X : A₀ := (1,0,0)
def Y : A₀ := (0,1,0)
def E : A₀ := (0,0,1)
def Z : A₀ := X + Y + E

def x (p : ℕ) : R p := (1,0)
def y (p : ℕ) : R p := (0,1)

def primary (p : ℕ) : A₀ →+ R p where
  toFun v := (v.1,v.2.1)
  map_zero' := by simp
  map_add' u v := by simp

theorem hx (p : ℕ) : (p : R p) * x p = 0 := by
  have hp : (p : R p) = 0 := Prod.ext (ZMod.natCast_self p) (ZMod.natCast_self p)
  rw [hp, zero_mul]

theorem hy (p : ℕ) : (p : R p) * y p = 0 := by
  have hp : (p : R p) = 0 := Prod.ext (ZMod.natCast_self p) (ZMod.natCast_self p)
  rw [hp, zero_mul]

theorem primary_X (p : ℕ) : primary p X = x p := by simp [primary, X, x]
theorem primary_Y (p : ℕ) : primary p Y = y p := by simp [primary, Y, y]
theorem primary_E (p : ℕ) : primary p E = 0 := by simp [primary, E]

theorem hX (p b : ℕ) [NeZero p] : primary p X = x p ^ (p ^ b) := by
  rw [primary_X]
  change ((1 : ZMod p), (0 : ZMod p)) = ((1 : ZMod p) ^ (p ^ b), (0 : ZMod p) ^ (p ^ b))
  rw [one_pow, zero_pow (pow_ne_zero _ (NeZero.ne p))]

theorem hY (p b : ℕ) [NeZero p] : primary p Y = y p ^ (p ^ b) := by
  rw [primary_Y]
  change ((0 : ZMod p), (1 : ZMod p)) = ((0 : ZMod p) ^ (p ^ b), (1 : ZMod p) ^ (p ^ b))
  rw [one_pow, zero_pow (pow_ne_zero _ (NeZero.ne p))]

theorem hZ (p b : ℕ) : primary p Z = (x p + y p) ^ (p ^ b) := by
  have h : x p + y p = 1 := by
    change ((1 : ZMod p) + 0, (0 : ZMod p) + 1) = (1,1)
    rw [add_zero, zero_add]
  rw [Z, map_add, map_add, primary_X, primary_Y, primary_E, add_zero, h, one_pow]

theorem primary_eq_zero_iff (p : ℕ) (v : A₀) :
    primary p v = 0 ↔ (p : ℤ) ∣ v.1 ∧ (p : ℤ) ∣ v.2.1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
    fun h => Prod.ext h.1 h.2⟩

variable {A : Type*} [AddCommGroup A]

/-- The additive map with arbitrary images of all three generators. -/
def send (X' Y' E' : A) : A₀ →+ A where
  toFun v := v.1 • X' + v.2.1 • Y' + v.2.2 • E'
  map_zero' := by simp
  map_add' u v := by
    change (u.1 + v.1) • X' + (u.2.1 + v.2.1) • Y' + (u.2.2 + v.2.2) • E' = _
    rw [add_smul, add_smul, add_smul]
    abel

@[simp] theorem send_X (X' Y' E' : A) : send X' Y' E' X = X' := by simp [send, X]
@[simp] theorem send_Y (X' Y' E' : A) : send X' Y' E' Y = Y' := by simp [send, Y]
@[simp] theorem send_E (X' Y' E' : A) : send X' Y' E' E = E' := by simp [send, E]
@[simp] theorem send_Z (X' Y' E' : A) : send X' Y' E' Z = X' + Y' + E' := by simp [Z]

/-- Only the images of pX, pY and E are needed to control the whole kernel. -/
theorem send_mem {p : ℕ} {X' Y' E' : A} (G : AddSubgroup A)
    (hX : p • X' ∈ G) (hY : p • Y' ∈ G) (hE : E' ∈ G)
    (v : A₀) (hv : primary p v = 0) : send X' Y' E' v ∈ G := by
  obtain ⟨⟨a,ha⟩, ⟨b,hb⟩⟩ := (primary_eq_zero_iff p v).mp hv
  change v.1 • X' + v.2.1 • Y' + v.2.2 • E' ∈ G
  rw [ha, hb, mul_comm (p : ℤ) a, mul_comm (p : ℤ) b, mul_smul, mul_smul,
    natCast_zsmul, natCast_zsmul]
  exact G.add_mem (G.add_mem (G.zsmul_mem hX a) (G.zsmul_mem hY b)) (G.zsmul_mem hE _)

#print axioms hX
#print axioms hY
#print axioms hZ
#print axioms send_mem

end GrossCrossings.Directional.LensFormal40
