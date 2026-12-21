import Main
import Lib.Analytic.Landau.PolarLandau
import Lean.Util.CollectAxioms

/-!
# Regularized arithmetic progression series and the Gross four-scale coefficient

This file uses the declarations of the actual compact proof directly. The
Dirichlet series below is weighted by von Mangoldt. The claims about that
series do not assume a prime counting error estimate, a Mellin inversion
theorem, absence of multiple zeros, or linear independence.
-/

noncomputable section

namespace GrossSeries24
open DirichletCharacter ArithmeticFunction.vonMangoldt Filter Topology
open scoped LSeries.notation

variable {q : ℕ} [NeZero q]

/-- The principal pole has been removed, including its value at one. -/
theorem entireNonzero (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1/2 < s.re) :
    entireL χ s ≠ 0 := by
  by_cases h : s = 1
  · subst s
    exact entireL_ne_zero χ (by simp)
  have hn := LFunction_ne_zero_of_half_lt_re q χ s hs (.inr h)
  unfold entireL
  split
  · rename_i hχ
    subst χ
    rw [LFunctionTrivChar₁, Function.update_of_ne h]
    exact mul_ne_zero (sub_ne_zero.mpr h) hn
  · exact hn

/-- Regular part of the residue class series, after subtracting its main pole. -/
def regular (a : ZMod q) (s : ℂ) : ℂ :=
  (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (-logDeriv (entireL χ) s)

/-- Actual series identity, valid for every unit residue class. -/
theorem series (a : ZMod q) (ha : IsUnit a) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum ↗(residueClass a) s ((q.totient : ℂ)⁻¹ / (s-1) + regular a s) := by
  classical
  have hu : IsUnit a⁻¹ := isUnit_of_dvd_one ⟨a, (ZMod.inv_mul_of_unit a ha).symm⟩
  have h := (LSeriesHasSum.sum (S := Finset.univ)
    fun (χ : DirichletCharacter ℂ q) _ =>
      (LSeriesHasSum_mul_vonMangoldt χ hs).smul (χ a⁻¹)).smul (q.totient : ℂ)⁻¹
  rw [residueClass_eq ha]
  unfold regular
  simp only [sub_eq_add_neg, mul_add, Finset.sum_add_distrib, ite_div, zero_div, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, MulChar.one_apply hu,
    ← mul_div_assoc, mul_one] at h ⊢
  exact h

theorem regularAnalytic (a : ZMod q) {s : ℂ} (hs : 1/2 < s.re) :
    AnalyticAt ℂ (regular a) s := by
  have hn (χ : DirichletCharacter ℂ q) := entireNonzero χ hs
  unfold regular
  fun_prop (disch := apply hn) [logDeriv]

/-- Complex residue with all characters sharing the same zero combined. -/
def coeff (a : ZMod q) (ρ : ℂ) : ℂ :=
  (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
    χ a⁻¹ * (-(analyticOrderNatAt (entireL χ) ρ : ℂ))

theorem regularResidue (a : ZMod q) (ρ : ℂ) :
    Tendsto (fun s => (s - ρ) * regular a s) (𝓝[≠] ρ) (𝓝 (coeff a ρ)) := by
  have ht (χ : DirichletCharacter ℂ q) :
      Tendsto (fun s => (s - ρ) * logDeriv (entireL χ) s) (𝓝[≠] ρ)
        (𝓝 (analyticOrderNatAt (entireL χ) ρ : ℂ)) := by
    simpa using (tendsto_sub_mul_logDeriv_entireL χ (s := ρ)).2
  have h := (tendsto_finsetSum Finset.univ (fun (χ : DirichletCharacter ℂ q) _ =>
    (ht χ).neg.const_mul (χ a⁻¹))).const_mul (q.totient : ℂ)⁻¹
  refine h.congr' (Eventually.of_forall fun s => ?_)
  change (q.totient : ℂ)⁻¹ * (∑ χ : DirichletCharacter ℂ q,
    χ a⁻¹ * (-((s - ρ) * logDeriv (entireL χ) s))) = (s - ρ) * regular a s
  rw [regular, mul_left_comm (s - ρ)]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun χ _ => by ring

/-- No pole of the regular part remains anywhere right of the critical line. -/
theorem coeffZero (a : ZMod q) {ρ : ℂ} (hs : 1/2 < ρ.re) :
    coeff a ρ = 0 := by
  have h (χ : DirichletCharacter ℂ q) : analyticOrderNatAt (entireL χ) ρ = 0 :=
    (tendsto_sub_mul_logDeriv_entireL χ (s := ρ)).1.mpr (entireNonzero χ hs)
  simp [coeff, h]

def scale (d : ℕ) (s : ℂ) := Complex.exp (s * (Real.log d : ℂ)) / s

def four (f : ZMod 24 → ℂ → ℂ) (s : ℂ) :=
  scale 3 s * f 13 s + scale 1 s * f 17 s + scale 5 s * f 19 s + scale 25 s * f 23 s

theorem fourAnalytic {s : ℂ} (hs : 1/2 < s.re) :
    AnalyticAt ℂ (four regular) s := by
  have hz : s ≠ 0 := by rintro rfl; norm_num at hs
  have h (d : ℕ) : AnalyticAt ℂ (scale d) s := by
    unfold scale
    fun_prop (disch := exact hz)
  exact (((h 3).mul (regularAnalytic 13 hs)).add ((h 1).mul (regularAnalytic 17 hs)) |>.add
    ((h 5).mul (regularAnalytic 19 hs))).add ((h 25).mul (regularAnalytic 23 hs))

/-- The residue of the four-scale sum is precisely the coefficient b of the note.
It is evaluated once at each distinct point, regardless of multiplicities. -/
theorem fourResidue (ρ : ℂ) (hρ : ρ ≠ 0) :
    Tendsto (fun s => (s - ρ) * four regular s) (𝓝[≠] ρ) (𝓝 (four coeff ρ)) := by
  have h (d : ℕ) (a : ZMod 24) :
      Tendsto (fun s => scale d s * ((s - ρ) * regular a s)) (𝓝[≠] ρ)
        (𝓝 (scale d ρ * coeff a ρ)) := by
    have hc : ContinuousAt (scale d) ρ := by
      unfold scale
      fun_prop (disch := exact hρ)
    exact (hc.continuousWithinAt).tendsto.mul (regularResidue a ρ)
  refine ((((h 3 13).add (h 1 17)).add (h 5 19)).add (h 25 23)).congr'
    (Eventually.of_forall fun s => ?_)
  simp only [four]
  ring

theorem fourZero {ρ : ℂ} (hr : 1/2 < ρ.re) : four coeff ρ = 0 := by
  simp [four, coeffZero _ hr]

/-- The four rows use units, with self-inverse representatives. -/
theorem classes (a : ZMod 24) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23) :
    IsUnit a ∧ a⁻¹ = a := by
  have ha' : a * a = 1 := by rcases ha with rfl | rfl | rfl | rfl <;> rfl
  have u : IsUnit a := isUnit_of_dvd_one ⟨a, ha'.symm⟩
  refine ⟨u, ?_⟩
  calc
    a⁻¹ = a⁻¹ * (a * a) := by rw [ha', mul_one]
    _ = a := by rw [← mul_assoc, ZMod.inv_mul_of_unit a u, one_mul]

/-- The specific main pole is 1/(8(s-1)). -/
theorem series24 (a : ZMod 24) (ha : a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum ↗(residueClass a) s ((8 : ℂ)⁻¹ / (s-1) + regular a s) := by
  simpa only [show Nat.totient 24 = 8 by decide, Nat.cast_ofNat] using
    series a (classes a ha).1 hs

end GrossSeries24
end

open Lean Elab Command

run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``GrossSeries24.entireNonzero, ``GrossSeries24.series,
                ``GrossSeries24.regularAnalytic, ``GrossSeries24.regularResidue,
                ``GrossSeries24.coeffZero, ``GrossSeries24.fourAnalytic,
                ``GrossSeries24.fourResidue, ``GrossSeries24.fourZero,
                ``GrossSeries24.classes, ``GrossSeries24.series24] do
    let deps ← collectAxioms name
    let extra := deps.filter fun a => !allowed.contains a
    unless extra.isEmpty do
      throwError "{name} depends on unexpected axioms {extra}"
    logInfo m!"{name} uses {deps}"
