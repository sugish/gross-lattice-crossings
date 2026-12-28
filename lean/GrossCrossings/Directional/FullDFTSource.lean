import GrossCrossings.Directional.FullDFTScale

/-!
# Fourth moment for the parity-resolved coefficient of one block

This is the full-denominator case of the coefficient in Section 1 of
the distinct-minor reduction. The estimate is uniform in the block,
the parity, the physical scale U and the dual cutoff V.
-/

noncomputable section

namespace GrossCrossings.Directional.FullDFT

open Finset ReturnArithmetic
open scoped ContDiff

variable {φ : Plane → ℝ} {K U : ℝ}

theorem box_card (hK : 0 ≤ K) (hU : 1 ≤ U) :
    ((box (K*U)).card : ℝ) ≤ (2*K+1)^2 * U^2 := by
  have hp : 0 ≤ K*U := mul_nonneg hK (zero_le_one.trans hU)
  have hn : 0 ≤ ⌊K*U⌋ := Int.floor_nonneg.mpr hp
  have hc : ((Icc (-⌊K*U⌋) ⌊K*U⌋).card : ℝ) ≤ (2*K+1)*U := by
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith [Int.floor_le (K*U)]
  rw [box,card_product,Nat.cast_mul,← sq,← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2

private theorem sum_box {w : Vec → ℂ} {C : ℝ} (hK : 0 ≤ K) (hU : 1 ≤ U)
    (hC : 0 ≤ C) (hw : ∀ v, ‖w v‖ ≤ C) :
    (∑ v ∈ box (K*U), ‖w v‖) ≤ (2*K+1)^2 * U^2 * C := by
  refine (sum_le_sum fun v _ => hw v).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (box_card hK hU) hC

/-- One common support and one constant, fixed before U and the parity. -/
theorem sampled_bounds (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U → ∀ ε : Parity, ∃ S : Finset Vec,
      (∑ v ∈ S, ‖weight φ ε U v‖) ≤ C * U^2 ∧
      ∀ t : Vec, t = (2,0) ∨ t = (0,2) →
        DifferenceBound S (weight φ ε U) N (C * U^2 * (2/U)^N) t := by
  obtain ⟨K,hK,hf⟩ := test_radius hc
  obtain ⟨A,hA,ha⟩ := sampled_norm hc hs 0
  obtain ⟨B,hB,hb⟩ := sampled_norm hc hs N
  let Z : ℝ := K + 2*N
  have hz : 0 ≤ Z := by unfold Z; positivity
  refine ⟨(2*Z+1)^2 * max A B,by positivity,fun U hU ε => ?_⟩
  have hU' := zero_lt_one.trans_le hU
  refine ⟨box (Z*U),?_,fun t ht => ⟨sampled_support hf hU ε ht,?_⟩⟩
  · have h (v : Vec) : ‖weight φ ε U v‖ ≤ max A B := by
      simpa using (ha U hU' ε (2,0) (Or.inl rfl) v).trans
        (by simp : A * (2/U)^0 ≤ max A B)
    exact (sum_box hz hU (by positivity) h).trans_eq (by ring)
  · have h (v : Vec) : ‖((fwdDiff t)^[N] (weight φ ε U)) v‖ ≤ max A B * (2/U)^N :=
      (hb U hU' ε t ht v).trans
        (mul_le_mul_of_nonneg_right (le_max_right A B) (by positivity))
    exact (sum_box hz hU (by positivity) h).trans_eq (by ring)

variable {D : ℕ} [NeZero D] {a b u : ℤ} {R V : ℝ}

/-- The full-denominator coefficient with one prescribed parity. -/
def source (φ : Plane → ℝ) (ε : Parity) (U : ℝ) (a b u : ℤ)
    (ho : Odd D) (j : (ZMod D)ˣ) : ℂ :=
  (D:ℂ)⁻¹ * ∑' v : Vec, weight φ ε U v *
    ZMod.stdAddChar ((↑(j * (twoUnit ho)⁻¹) : ZMod D) * quadratic D a b u v)

theorem source_eq (S : Finset Vec) (ε : Parity) (ho : Odd D)
    (hw : ∀ v ∉ S, weight φ ε U v = 0) (j : (ZMod D)ˣ) :
    source φ ε U a b u ho j =
      coefficient S (quadratic D a b u) (weight φ ε U) (twoUnit ho) j := by
  unfold source coefficient
  congr 1
  exact tsum_eq_sum fun v hv => by rw [hw v hv,zero_mul]

/-- The only remaining counting input on the right side is the *integer*
additive energy in the dual box. In particular no proper divisor of D
occurs in this estimate. -/
theorem source_fourth (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : ℕ} [NeZero D] (ho : Odd D) {a b u : ℤ},
      minor a b u = D → BlockUnit.Primitive a b u → 0 < a →
      ∀ {R V U : ℝ}, SmallBlock a b u R → 0 < R → 0 < V → 8*R*V^2 < D →
      1 ≤ U → ∀ ε : Parity,
      (∑ j : (ZMod D)ˣ, ‖source φ ε U a b u ho j‖^4) ≤
        8 * ((C*U^2/D)^4 * (energy a b u (box V) : ℝ) +
          (C*U^2 * (R/(U*V))^N)^4) / D := by
  obtain ⟨C,hC,h⟩ := sampled_bounds hc hs N
  refine ⟨C,hC,fun {d} _ ho {p q z} hm hp ha {R V U} hR hR' hV hsmall hU ε => ?_⟩
  obtain ⟨S,hw,hdis⟩ := h U hU ε
  have hx := hdis (2,0) (Or.inl rfl)
  have hy := hdis (0,2) (Or.inr rfl)
  have hw' : ∀ v ∉ S, weight φ ε U v = 0 := hx.1 0 (Nat.zero_le _)
  simp_rw [source_eq S ε ho hw']
  refine (box_fourth S _ ho hm hp ha hR hR' hV hsmall hw hx hy).trans_eq ?_
  have hU' := zero_lt_one.trans_le hU
  rw [mul_assoc (C*U^2),← mul_pow,show (2/U)*(R/(2*V)) = R/(U*V) by field_simp]

end GrossCrossings.Directional.FullDFT
