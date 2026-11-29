import GrossCrossings.FamilyNorm
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.LinearAlgebra.StdBasis

/-! The integral even-Clifford multiplication in the basis
`1, I = e₂e₃, J = e₃e₁, K = e₁e₂` for the ternary form with coefficients
`(1,4,c,u,v,1)`. All four parameters rows use the same multiplication table. -/

namespace GrossCrossings.Orders

@[ext] structure Elem where
  s : ℤ
  i : ℤ
  j : ℤ
  k : ℤ
  deriving DecidableEq, Repr

def scalar (t : ℤ) : Elem := ⟨t, 0, 0, 0⟩
def add (a b : Elem) : Elem := ⟨a.s+b.s, a.i+b.i, a.j+b.j, a.k+b.k⟩
def scale (t : ℤ) (a : Elem) : Elem := ⟨t*a.s, t*a.i, t*a.j, t*a.k⟩

def mul (c u v : ℤ) (a b : Elem) : Elem := ⟨
  a.s*b.s - 4*c*a.i*b.i - c*a.j*b.j - 4*a.k*b.k +
    c*a.i*b.j + u*a.j*b.k + 4*v*a.k*b.i - u*v*a.j*b.i - v*a.k*b.j - u*a.i*b.k,
  a.s*b.i + a.i*b.s + u*a.i*b.i - a.j*b.k + v*a.j*b.i + a.k*b.j + a.i*b.k,
  a.s*b.j + a.j*b.s + v*a.j*b.j - 4*a.k*b.i + u*a.j*b.i + a.k*b.j + 4*a.i*b.k,
  a.s*b.k + a.k*b.s + a.k*b.k - c*a.i*b.j + c*a.j*b.i + v*a.k*b.j + u*a.i*b.k⟩

def trace (u v : ℤ) (a : Elem) : ℤ := 2*a.s + u*a.i + v*a.j + a.k

def conj (u v : ℤ) (a : Elem) : Elem :=
  ⟨a.s+u*a.i+v*a.j+a.k, -a.i, -a.j, -a.k⟩

def norm (c u v : ℤ) (a : Elem) : ℤ :=
  a.s^2 + a.s*(u*a.i+v*a.j+a.k) + 4*c*a.i^2 + c*a.j^2 + 4*a.k^2 +
    (u*v-c)*a.i*a.j + (v-u)*a.j*a.k + (u-4*v)*a.i*a.k

def redDisc (c u v : ℤ) : ℤ := 15*c-u^2-4*v^2+u*v

theorem scalar_mul (c u v t : ℤ) (a : Elem) :
    mul c u v (scalar t) a = scale t a := by
  ext <;> simp [mul, scalar, scale]

theorem mul_scalar (c u v t : ℤ) (a : Elem) :
    mul c u v a (scalar t) = scale t a := by
  ext <;> simp [mul, scalar, scale, Int.mul_comm]

theorem mul_add (c u v : ℤ) (a b d : Elem) :
    mul c u v a (add b d) = add (mul c u v a b) (mul c u v a d) := by
  ext <;> dsimp [mul, add] <;> ring

theorem add_mul (c u v : ℤ) (a b d : Elem) :
    mul c u v (add a b) d = add (mul c u v a d) (mul c u v b d) := by
  ext <;> dsimp [mul, add] <;> ring

theorem mul_assoc (c u v : ℤ) (a b d : Elem) :
    mul c u v (mul c u v a b) d = mul c u v a (mul c u v b d) := by
  ext <;> dsimp [mul] <;> ring

theorem conj_involutive (u v : ℤ) (a : Elem) : conj u v (conj u v a) = a := by
  ext <;> dsimp [conj] <;> ring

theorem conj_mul (c u v : ℤ) (a b : Elem) :
    conj u v (mul c u v a b) = mul c u v (conj u v b) (conj u v a) := by
  ext <;> dsimp [mul, conj] <;> ring

theorem add_conj (u v : ℤ) (a : Elem) :
    add a (conj u v a) = scalar (trace u v a) := by
  ext <;> dsimp [trace, conj, add, scalar] <;> ring

theorem mul_conj_self (c u v : ℤ) (a : Elem) :
    mul c u v a (conj u v a) = scalar (norm c u v a) := by
  ext <;> dsimp [mul, conj, norm, scalar] <;> ring

theorem norm_mul (c u v : ℤ) (a b : Elem) :
    norm c u v (mul c u v a b) = norm c u v a * norm c u v b := by
  have h := mul_conj_self c u v (mul c u v a b)
  rw [conj_mul, mul_assoc, ← mul_assoc c u v b, mul_conj_self,
    ← mul_assoc, mul_scalar, ← scalar_mul, mul_assoc, mul_conj_self, scalar_mul] at h
  simpa [scale, scalar, Int.mul_comm] using congrArg Elem.s h.symm

/-- Projection to the Gross lattice, in integral coordinates. -/
def project (u v : ℤ) (a : Elem) : Elem :=
  add (scale 2 a) (scalar (-trace u v a))

def grossPoint (u v x y z : ℤ) : Elem := ⟨-u*x-v*y-z, 2*x, 2*y, 2*z⟩

theorem project_eq (u v : ℤ) (a : Elem) :
    project u v a = grossPoint u v a.i a.j a.k := by
  ext <;> dsimp [project, add, scale, scalar, trace, grossPoint] <;> ring

theorem trace_grossPoint (u v x y z : ℤ) : trace u v (grossPoint u v x y z) = 0 := by
  dsimp [trace, grossPoint]
  ring

theorem grossPoint_inj (u v x y z X Y Z : ℤ) :
    grossPoint u v x y z = grossPoint u v X Y Z ↔ x = X ∧ y = Y ∧ z = Z := by
  constructor
  · intro h
    have hx := congrArg Elem.i h
    have hy := congrArg Elem.j h
    have hz := congrArg Elem.k h
    dsimp [grossPoint] at hx hy hz
    omega
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

theorem mem_project_range (u v : ℤ) (q : Elem) :
    (∃ a, project u v a = q) ↔ ∃ x y z, grossPoint u v x y z = q := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, _, _, (project_eq _ _ _).symm⟩
  · rintro ⟨x, y, z, rfl⟩
    exact ⟨⟨0,x,y,z⟩, project_eq ..⟩

theorem norm_grossPoint (c u v x y z : ℤ) :
    norm c u v (grossPoint u v x y z) = adjugateNorm c u v x y z := by
  dsimp [norm, grossPoint, adjugateNorm]
  ring

theorem family_norm_project (f : Family) (k : ℤ) (a : Elem) :
    norm (f.c k) f.u f.v (project f.u f.v a) = f.norm k a.i a.j a.k := by
  rw [project_eq]
  exact norm_grossPoint ..

/-- Ordered triples parametrize the entire Gross lattice, with no multiplicity. -/
def grossEquiv (u v : ℤ) : (ℤ × ℤ × ℤ) ≃ Set.range (project u v) where
  toFun xyz := ⟨grossPoint u v xyz.1 xyz.2.1 xyz.2.2,
    ⟨⟨0, xyz.1, xyz.2.1, xyz.2.2⟩, project_eq ..⟩⟩
  invFun q := (q.val.i/2, q.val.j/2, q.val.k/2)
  left_inv := by
    rintro ⟨x,y,z⟩
    simp [grossPoint]
  right_inv := by
    rintro ⟨_, a, rfl⟩
    apply Subtype.ext
    simp [project_eq, grossPoint]

theorem four_norm (c u v : ℤ) (a : Elem) :
    4 * norm c u v a = (trace u v a)^2 + adjugateNorm c u v a.i a.j a.k := by
  dsimp [norm, trace, adjugateNorm]
  ring

theorem family_redDisc (f : Family) (k : ℤ) : redDisc (f.c k) f.u f.v = f.p k := by
  cases f <;> dsimp [redDisc, Family.p, Family.c, Family.u, Family.v] <;> ring

def basis : Fin 4 → Elem :=
  ![scalar 1, ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩]

/-- The positive-sign trace pairing, evaluated on actual products of basis elements. -/
def traceGram (c u v : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => trace u v (mul c u v (basis i) (conj u v (basis j)))

theorem traceGram_eq (c u v : ℤ) :
    traceGram c u v = !![2, u, v, 1;
      u, 8*c, u*v-c, u-4*v; v, u*v-c, 2*c, v-u; 1, u-4*v, v-u, 8] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [traceGram, basis, trace, mul, conj, scalar] <;> ring

theorem det_traceGram (c u v : ℤ) : (traceGram c u v).det = (redDisc c u v)^2 := by
  rw [traceGram_eq, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_fin_three, Matrix.submatrix_apply]
  let D (a b c d e f g h i : ℤ) := a*e*i-a*f*h-b*d*i+b*f*g+c*d*h-c*e*g
  let B := 8*c
  let C := u*v-c
  let E := u-4*v
  let F := 2*c
  let G := v-u
  change (-1:ℤ)^0*2*D B C E C F G E G 8 +
    ((-1:ℤ)^1*u*D u C E v F G 1 G 8 +
    ((-1:ℤ)^2*v*D u B E v C G 1 E 8 +
    ((-1:ℤ)^3*1*D u B C v C F 1 E G + 0))) = _
  dsimp [D, B, C, E, F, G, redDisc]
  ring

theorem family_det_traceGram (f : Family) (k : ℤ) :
    (traceGram (f.c k) f.u f.v).det = (f.p k)^2 := by rw [det_traceGram, family_redDisc]

/-- Parameter-indexed type carrying the integral Clifford order as a ring. -/
@[implicit_reducible] def RingModel (_c _u _v : ℤ) := Elem

instance (c u v : ℤ) : Add (RingModel c u v) := ⟨add⟩
instance (c u v : ℤ) : Mul (RingModel c u v) := ⟨mul c u v⟩
instance (c u v : ℤ) : Neg (RingModel c u v) := ⟨scale (-1)⟩
instance (c u v : ℤ) : Zero (RingModel c u v) := ⟨scalar 0⟩
instance (c u v : ℤ) : One (RingModel c u v) := ⟨scalar 1⟩

instance (c u v : ℤ) : Ring (RingModel c u v) := by
  apply Ring.ofMinimalAxioms
  · intro a b d
    change add (add a b) d = add a (add b d)
    ext <;> dsimp [add] <;> ring
  · intro a
    change add (scalar 0) a = a
    ext <;> simp [add, scalar]
  · intro a
    change add (scale (-1) a) a = scalar 0
    ext <;> simp [add, scalar, scale]
  · exact mul_assoc c u v
  · intro a
    change mul c u v (scalar 1) a = a
    rw [scalar_mul]
    ext <;> simp [scale]
  · intro a
    change mul c u v a (scalar 1) = a
    rw [mul_scalar]
    ext <;> simp [scale]
  · exact mul_add c u v
  · exact add_mul c u v

/-- Coordinates identify the additive group of the order with the integer grid. -/
def coordEquiv (c u v : ℤ) : RingModel c u v ≃+ (Fin 4 → ℤ) where
  toFun a := ![Elem.s a, Elem.i a, Elem.j a, Elem.k a]
  invFun a := ⟨a 0, a 1, a 2, a 3⟩
  left_inv := by intro a; rfl
  right_inv := by intro a; funext i; fin_cases i <;> rfl
  map_add' := by intro a b; funext i; fin_cases i <;> rfl

/-- A free integral basis of the order, indexed by four elements. -/
noncomputable def integralBasis (c u v : ℤ) : Module.Basis (Fin 4) ℤ (RingModel c u v) :=
  Module.Basis.ofEquivFun (coordEquiv c u v).toIntLinearEquiv

theorem integralBasis_eq (c u v : ℤ) (i : Fin 4) :
    integralBasis c u v i = (basis i : RingModel c u v) := by
  simp only [integralBasis, Module.Basis.coe_ofEquivFun]
  fin_cases i <;> rfl

end GrossCrossings.Orders
