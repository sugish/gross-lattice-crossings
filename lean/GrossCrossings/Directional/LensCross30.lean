import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # A unitary frame for the order-three scalar action on the five-sphere

The complex bilinear cross product is corrected by a rank-one term.
Its adjoint is the same formula with the argument negated and conjugated.
-/

noncomputable section

namespace GrossCrossings.Directional.LensCross30

abbrev Vec := Fin 3 → ℂ

private def cross (x v : Vec) : Vec :=
  ![x 1 * v 2 - x 2 * v 1, x 2 * v 0 - x 0 * v 2, x 0 * v 1 - x 1 * v 0]

private def form (x v : Vec) : ℂ := ∑ i, star (x i) * v i

def F (x v : Vec) : Vec := cross x v + form x v • star x

def D (x y : Vec) : Vec := F (-star x) (F (-y) ![1, 0, 0])

private theorem continuous_F : Continuous (fun z : Vec × Vec => F z.1 z.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [F, cross, form, Fin.sum_univ_succ] <;> fun_prop

theorem continuous_D : Continuous (fun z : Vec × Vec => D z.1 z.2) := by
  have h : Continuous (fun z : Vec × Vec => F (-z.2) ![1, 0, 0]) :=
    continuous_F.comp ((continuous_snd.neg).prodMk continuous_const)
  exact continuous_F.comp ((continuous_fst.star.neg).prodMk h)

private theorem F_zero (x : Vec) : F x 0 = 0 := by
  ext i
  fin_cases i <;> simp [F, cross, form]

theorem F_adjoint_F (x v : Vec) (hx : ∑ i, star (x i) * x i = 1) :
    F (-star x) (F x v) = v := by
  calc
    F (-star x) (F x v) =
        form x x • v + ((form x x - 1) * form x v) • x := by
      ext i
      fin_cases i <;> simp [F, cross, form, Fin.sum_univ_succ] <;> ring
    _ = v := by rw [show form x x = 1 from hx]; simp

private theorem F_ne_zero (x v : Vec) (hx : ∑ i, star (x i) * x i = 1)
    (hv : v ≠ 0) : F x v ≠ 0 := by
  intro h
  apply hv
  rw [← F_adjoint_F x v hx, h, F_zero]

theorem D_neg (x : Vec) (hx : ∑ i, star (x i) * x i = 1) :
    D x (-x) = ![1, 0, 0] := by
  rw [D, neg_neg, F_adjoint_F x _ hx]

theorem D_ne_zero (x y : Vec) (hx : ∑ i, star (x i) * x i = 1)
    (hy : ∑ i, star (y i) * y i = 1) : D x y ≠ 0 := by
  have h₁ : ∑ i, star ((-star x) i) * (-star x) i = 1 := by
    simpa [mul_comm] using hx
  have h₂ : ∑ i, star ((-y) i) * (-y) i = 1 := by simpa using hy
  apply F_ne_zero _ _ h₁
  apply F_ne_zero _ _ h₂
  intro h
  simpa using congrFun h 0

private theorem F_smul (a b : ℂ) (ha : star a = a ^ 2) (ha3 : a ^ 3 = 1)
    (x v : Vec) : F (a • x) (b • v) = (a * b) • F x v := by
  have ha2 : star a ^ 2 = a := by
    rw [ha, ← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_succ, ha3, one_mul]
  have hc : cross (a • x) (b • v) = (a * b) • cross x v := by
    ext i
    fin_cases i <;> simp [cross] <;> ring
  have hf : form (a • x) (b • v) = (star a * b) * form x v := by
    simp [form, Fin.sum_univ_succ]
    ring
  rw [F, F, hc, hf, star_smul, smul_add, smul_smul, smul_smul]
  rw [show star a * b * form x v * star a = a * b * form x v by
    calc
      _ = star a ^ 2 * b * form x v := by ring
      _ = _ := by rw [ha2]]

theorem D_smul (a b : ℂ) (ha : star a = a ^ 2) (hb : star b = b ^ 2)
    (ha3 : a ^ 3 = 1) (hb3 : b ^ 3 = 1) (x y : Vec) :
    D (a • x) (b • y) = (star a * b) • D x y := by
  have h₁ : star (star a) = star a ^ 2 := by
    simpa only [star_pow] using congrArg star ha
  have h₂ : star a ^ 3 = 1 := by simpa using congrArg star ha3
  have h₃ : F (b • (-y)) ![1, 0, 0] = b • F (-y) ![1, 0, 0] := by
    simpa using F_smul b 1 hb hb3 (-y) ![1, 0, 0]
  rw [D, D, star_smul, ← smul_neg, ← smul_neg, h₃, F_smul _ _ h₁ h₂]

end GrossCrossings.Directional.LensCross30
