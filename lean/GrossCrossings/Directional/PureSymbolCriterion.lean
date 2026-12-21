import GrossCrossings.Directional.PureSymbolEquiv
import GrossCrossings.Directional.PrescribedModel
import GrossCrossings.Directional.LawSymbolChange

/-!
# Rational criteria for equivalence of definite symbols

An algebra equivalence restricts to an isometry on pure quaternions.
Conversely the images of two coordinate axes with their three prescribed
norms already suffice. The common-slot criterion uses only binary norms.
All criteria are over the rationals. The passage from local ramification
data to any one of these global conditions remains a separate input.
-/

namespace GrossCrossings.Directional.GrossBridge

variable {a b c d : ℕ}

private abbrev SymbolQ (a b : ℕ) := QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(b : ℚ))

/-- Rational isometry of the pure ternary forms. -/
def SymbolPureIsometry (a b c d : ℕ) : Prop :=
  ∃ T : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), ∀ v, symbolPureNorm c d (T v) = symbolPureNorm a b v

/-- The first two axes can be represented by orthogonal pure vectors. -/
def SymbolPurePair (a b c d : ℕ) : Prop :=
  ∃ v w : Fin 3 → ℚ, symbolPureNorm c d v = (a : ℚ) ∧
    symbolPureNorm c d w = (b : ℚ) ∧ symbolPureNorm c d (v + w) = (a : ℚ) + (b : ℚ)

private theorem pure_injective (a b : ℕ) :
    Function.Injective (symbolPure a b (K := ℚ)) := by
  intro v w h
  funext i
  fin_cases i
  · exact congrArg QuaternionAlgebra.imI h
  · exact congrArg QuaternionAlgebra.imJ h
  · exact congrArg QuaternionAlgebra.imK h

private theorem pure_smul (a b : ℕ) (r : ℚ) (v : Fin 3 → ℚ) :
    symbolPure a b (r • v) = r • symbolPure a b v := by
  apply QuaternionAlgebra.ext <;> simp [symbolPure]

/-- If x² is scalar, then twice the real part of x times x is scalar.
Applying the inverse equivalence and taking real parts rules out any
nonzero real part in the image of a pure element. -/
private theorem pure_map_re (e : SymbolQ a b ≃ₐ[ℚ] SymbolQ c d) (v : Fin 3 → ℚ) :
    (e (symbolPure a b v)).re = 0 := by
  let x := e (symbolPure a b v)
  have hx : x * x = algebraMap ℚ _ (-symbolPureNorm a b v) := by
    dsimp only [x]
    rw [← map_mul, symbolPure_mul_self, e.commutes]
  have hs : (2 * x.re) • x = algebraMap ℚ _ (2 * x.re * x.re) := by
    apply QuaternionAlgebra.ext
    · simp [QuaternionAlgebra.algebraMap_eq, smul_eq_mul]
    · have hi := congrArg QuaternionAlgebra.imI hx
      simp [QuaternionAlgebra.algebraMap_eq, smul_eq_mul, -mul_eq_zero] at hi ⊢
      linear_combination hi
    · have hj := congrArg QuaternionAlgebra.imJ hx
      simp [QuaternionAlgebra.algebraMap_eq, smul_eq_mul, -mul_eq_zero] at hj ⊢
      linear_combination hj
    · have hk := congrArg QuaternionAlgebra.imK hx
      simp [QuaternionAlgebra.algebraMap_eq, smul_eq_mul, -mul_eq_zero] at hk ⊢
      linear_combination hk
  change (2 * x.re) • e (symbolPure a b v) = _ at hs
  rw [← map_smul, ← e.commutes] at hs
  have h := congrArg QuaternionAlgebra.re (e.injective hs)
  simp [symbolPure, QuaternionAlgebra.algebraMap_eq] at h
  exact h

private def pureMap (e : SymbolQ a b ≃ₐ[ℚ] SymbolQ c d) (v : Fin 3 → ℚ) : Fin 3 → ℚ :=
  let x := e (symbolPure a b v)
  ![x.imI, x.imJ, x.imK]

private theorem pureMap_spec (e : SymbolQ a b ≃ₐ[ℚ] SymbolQ c d) (v : Fin 3 → ℚ) :
    symbolPure c d (pureMap e v) = e (symbolPure a b v) :=
  QuaternionAlgebra.ext (pure_map_re e v).symm rfl rfl rfl

private def pureLinearEquiv (e : SymbolQ a b ≃ₐ[ℚ] SymbolQ c d) :
    (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ) where
  toFun := pureMap e
  invFun := pureMap e.symm
  left_inv v := by
    apply pure_injective a b
    rw [pureMap_spec, pureMap_spec, e.symm_apply_apply]
  right_inv v := by
    apply pure_injective c d
    rw [pureMap_spec, pureMap_spec, e.apply_symm_apply]
  map_add' v w := by
    apply pure_injective c d
    rw [pureMap_spec, symbolPure_add, map_add, symbolPure_add, pureMap_spec, pureMap_spec]
  map_smul' r v := by
    apply pure_injective c d
    simp only [pureMap_spec, pure_smul, map_smul, RingHom.id_apply]

/-- Restriction to pure elements gives the necessary isometry. -/
theorem symbol_equiv_iff_pureIsometry (ha : 0 < a) (hb : 0 < b) :
    Nonempty (QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(b : ℚ)) ≃ₐ[ℚ]
      QuaternionAlgebra ℚ (-(c : ℚ)) 0 (-(d : ℚ))) ↔ SymbolPureIsometry a b c d := by
  constructor
  · rintro ⟨e⟩
    refine ⟨pureLinearEquiv e, fun v => ?_⟩
    change symbolPureNorm c d (pureMap e v) = _
    apply neg_injective
    apply (algebraMap ℚ (SymbolQ c d)).injective
    rw [← symbolPure_mul_self, pureMap_spec, ← map_mul, symbolPure_mul_self, e.commutes]
  · rintro ⟨T,hT⟩
    exact ⟨symbolEquivOfPureIsometry ha hb T hT⟩

/-- Three scalar equations in six rational coordinates suffice. -/
theorem symbol_equiv_iff_purePair (ha : 0 < a) (hb : 0 < b) :
    Nonempty (QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(b : ℚ)) ≃ₐ[ℚ]
      QuaternionAlgebra ℚ (-(c : ℚ)) 0 (-(d : ℚ))) ↔ SymbolPurePair a b c d := by
  constructor
  · intro h
    obtain ⟨T,hT⟩ := (symbol_equiv_iff_pureIsometry ha hb).mp h
    refine ⟨T ![1, 0, 0], T ![0, 1, 0], ?_, ?_, ?_⟩
    · rw [hT]
      simp [symbolPureNorm]
    · rw [hT]
      simp [symbolPureNorm]
    · rw [← map_add, hT]
      simp [symbolPureNorm]
  · rintro ⟨v,w,hv,hw,hvw⟩
    exact ⟨symbolEquivOfPurePair ha hb v w hv hw hvw⟩

/-- A common positive second parameter is reached from either side by
a binary norm. Changing the first parameter with that second parameter
fixed amounts to a third binary norm. -/
def SymbolCommonSlot (a b c d : ℕ) : Prop :=
  ∃ s x y z t u v : ℚ, 0 < s ∧
    s = (b : ℚ) * (x ^ 2 + (a : ℚ) * y ^ 2) ∧
    s = (d : ℚ) * (z ^ 2 + (c : ℚ) * t ^ 2) ∧
    (a : ℚ) = (c : ℚ) * (u ^ 2 + s * v ^ 2)

/-- For a given pure vector p, find a nonzero vector (0,z,t) orthogonal
to p. If p lies along the first axis we use the second axis itself. -/
private theorem orthogonal_slot (hc : 0 < c) (hd : 0 < d) (p : Fin 3 → ℚ) :
    ∃ z t v : ℚ, 0 < (d : ℚ) * (z ^ 2 + (c : ℚ) * t ^ 2) ∧
      symbolPureNorm c d p = (c : ℚ) *
        (p 0 ^ 2 + ((d : ℚ) * (z ^ 2 + (c : ℚ) * t ^ 2)) * v ^ 2) ∧
      symbolPureNorm c d (p + ![0,z,t]) =
        symbolPureNorm c d p + (d : ℚ) * (z ^ 2 + (c : ℚ) * t ^ 2) := by
  have hc' : 0 < (c : ℚ) := Nat.cast_pos.mpr hc
  have hd' : 0 < (d : ℚ) := Nat.cast_pos.mpr hd
  by_cases h : p 1 = 0 ∧ p 2 = 0
  · refine ⟨1, 0, 0, ?_, ?_, ?_⟩ <;> simp [symbolPureNorm, h.1, h.2, hd']
  refine ⟨(c : ℚ) * p 2, -p 1, (c : ℚ)⁻¹, ?_, ?_, ?_⟩
  · rcases not_and_or.mp h with h1 | h2
    · have hn := neg_ne_zero.mpr h1
      positivity
    · positivity
  · unfold symbolPureNorm
    field_simp
    ring
  · simp [symbolPureNorm]
    ring

/-- Pulling the orthogonal vector back forces its first coordinate to vanish. -/
theorem SymbolPureIsometry.commonSlot (h : SymbolPureIsometry a b c d)
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) : SymbolCommonSlot a b c d := by
  obtain ⟨T,hT⟩ := h
  let i : Fin 3 → ℚ := ![1,0,0]
  have hi : symbolPureNorm a b i = (a : ℚ) := by simp [i, symbolPureNorm]
  obtain ⟨z,t,v,hs,hv,horth⟩ := orthogonal_slot hc hd (T i)
  let w := T.symm ![0,z,t]
  have hw : T w = ![0,z,t] := T.apply_symm_apply _
  have hnorm : symbolPureNorm a b w = (d : ℚ) * (z ^ 2 + (c : ℚ) * t ^ 2) := by
    rw [← hT, hw]
    simp [symbolPureNorm]
    ring
  have hsum : symbolPureNorm a b (i + w) = symbolPureNorm a b i + symbolPureNorm a b w := by
    rw [← hT, map_add, hw, horth, hT, hnorm]
  have ha' : 0 < (a : ℚ) := Nat.cast_pos.mpr ha
  have h0 : w 0 = 0 := by
    have he : (2 * (a : ℚ)) * w 0 = 0 := by
      simp [symbolPureNorm, i] at hsum
      linear_combination hsum
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  refine ⟨_, w 1, w 2, z, t, T i 0, v, hs, ?_, rfl, ?_⟩
  · rw [← hnorm]
    simp [symbolPureNorm, h0]
    ring
  · rw [hT, hi] at hv
    exact hv

/-- Interchange the two pure generators and negate their product. -/
private def swapSymbol (r s : ℚ) :
    QuaternionAlgebra ℚ (-r) 0 (-s) ≃ₐ[ℚ] QuaternionAlgebra ℚ (-s) 0 (-r) where
  toFun x := ⟨x.re, x.imJ, x.imI, -x.imK⟩
  invFun x := ⟨x.re, x.imJ, x.imI, -x.imK⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' x y := by ext <;> simp <;> ring
  map_add' x y := by ext <;> simp; ring
  commutes' x := by simp [QuaternionAlgebra.algebraMap_eq]

private theorem change_second {r s t x y : ℚ} (ht : 0 < t)
    (h : t = s * (x ^ 2 + r * y ^ 2)) :
    Nonempty (QuaternionAlgebra ℚ (-r) 0 (-t) ≃ₐ[ℚ] QuaternionAlgebra ℚ (-r) 0 (-s)) := by
  have hn : x ^ 2 + r * y ^ 2 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h
    exact ht.ne' h
  rw [h]
  exact ⟨symbolChange r s x y hn⟩

/-- The three binary norm equations are necessary and sufficient. -/
theorem symbol_equiv_iff_commonSlot (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Nonempty (QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(b : ℚ)) ≃ₐ[ℚ]
      QuaternionAlgebra ℚ (-(c : ℚ)) 0 (-(d : ℚ))) ↔ SymbolCommonSlot a b c d := by
  constructor
  · intro h
    exact ((symbol_equiv_iff_pureIsometry ha hb).mp h).commonSlot ha hc hd
  · rintro ⟨s,x,y,z,t,u,v,hs,h₁,h₂,h₃⟩
    obtain ⟨e⟩ := change_second hs h₁
    obtain ⟨f⟩ := change_second hs h₂
    obtain ⟨g⟩ := change_second (Nat.cast_pos.mpr ha) h₃
    exact ⟨(((e.symm.trans (swapSymbol a s)).trans g).trans (swapSymbol s c)).trans f⟩

/-- A rational criterion required for every pair with the given local ramification. -/
def GlobalSymbolCriterion (P : ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ (p a b c d : ℕ), p.Prime → 0 < a → 0 < b → 0 < c → 0 < d →
    SymbolRamification p a b → SymbolRamification p c d → P a b c d

namespace GlobalSymbolUniqueness

private theorem iff_criterion {P : ℕ → ℕ → ℕ → ℕ → Prop}
    (h : ∀ {a b c d : ℕ}, 0 < a → 0 < b → 0 < c → 0 < d →
      (Nonempty (SymbolQ a b ≃ₐ[ℚ] SymbolQ c d) ↔ P a b c d)) :
    GlobalSymbolUniqueness ↔ GlobalSymbolCriterion P := by
  constructor
  · intro hu p a b c d hp ha hb hc hd hab hcd
    exact (h ha hb hc hd).mp (hu p a b c d hp ha hb hc hd hab hcd)
  · intro hu p a b c d hp ha hb hc hd hab hcd
    exact (h ha hb hc hd).mpr (hu p a b c d hp ha hb hc hd hab hcd)

theorem iff_pureIsometry :
    GlobalSymbolUniqueness ↔ GlobalSymbolCriterion SymbolPureIsometry :=
  iff_criterion fun ha hb _ _ => symbol_equiv_iff_pureIsometry ha hb

theorem iff_purePair :
    GlobalSymbolUniqueness ↔ GlobalSymbolCriterion SymbolPurePair :=
  iff_criterion fun ha hb _ _ => symbol_equiv_iff_purePair ha hb

theorem iff_commonSlot :
    GlobalSymbolUniqueness ↔ GlobalSymbolCriterion SymbolCommonSlot :=
  iff_criterion fun ha hb hc hd => symbol_equiv_iff_commonSlot ha hb hc hd

end GlobalSymbolUniqueness

end GrossCrossings.Directional.GrossBridge
