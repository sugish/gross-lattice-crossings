import GrossCrossings.Directional.LawCommonSpan
import GrossCrossings.Directional.LawAxisGap

/-!
# Realizing every long-axis obstruction in a single rational span

The two completions have the same marked plane of determinant 24p.
Its symbol identifies their rational spans without a global classification.
The strict bound also works at a grid point, even when B is not known
in advance to be less than the prime.
-/

open Matrix
namespace GrossCrossings.Directional.LongAxis
open GrossBridge GrossModel OrderSubring

variable {p B : ℕ} {d b W u v c : ℤ} {x : ℝ}

/-- The marked coordinate plane determines the same symbol for both
completions. Each is an instance of this base calculation. -/
private theorem plane_data (hd : d = 24*b-W^2) (hpos : 0 < d)
    (hdet : (base b W u v c).det = 2*(p:ℤ)) :
    Admissible p (base b W u v c) ∧
    (base b W u v c).adjugate 2 2 = (d.toNat:ℤ) ∧
    (base b W u v c).adjugate 2 2 * (base b W u v c).adjugate 1 1 -
      (base b W u v c).adjugate 2 1 ^ 2 = ((24*p:ℕ):ℤ) := by
  have hx : (base b W u v c).adjugate 2 2 = d := by
    simp only [base, Matrix.adjugate_fin_three, Matrix.cons_val, Matrix.of_apply]
    rw [hd]
    ring
  rw [Int.toNat_of_nonneg hpos.le]
  refine ⟨⟨hdet,⟨c,6,W,b,v,u,rfl⟩,Or.inl ⟨by change (0:ℤ) < 12; decide,
    hx.symm ▸ hpos⟩⟩,hx,?_⟩
  push_cast
  simp only [base, Matrix.adjugate_fin_three, Matrix.det_fin_three,
    Matrix.cons_val, Matrix.of_apply] at hdet ⊢
  linarith only [hdet]

variable (hp : p.Prime) (hs : 1468408 ≤ p)
  (hB : ∀ S : Subring H, Nonempty (TraceBasis p S) →
    maximalMaximum (Algebra.adjoin ℚ (S : Set H)) ≤ B)

include hp hs hB

/-- No separate upper bound on B is needed for the strict inequality.
Equality itself would imply B < p, contradicting divisibility by p. -/
theorem long_span_lower (hbig : 300 ≤ d) (hd : d = 24*b-W^2)
    (hw : 1 ≤ W ∧ W ≤ 6) (hsize : d^2 ≤ (p:ℤ))
    (hdiv : d ∣ (p:ℤ)+6*u^2-W*u*v+b*v^2) :
    4*(p:ℤ)*b < d*(B:ℤ) := by
  obtain ⟨c,hc⟩ := hdiv
  obtain ⟨hM,hN,_⟩ := completions hd hc.symm
  obtain ⟨hm,hx,hmn⟩ := plane_data hd (by omega) hM
  have hd' : d = 24*(b+W^2)-(5*W)^2 := by linarith only [hd]
  obtain ⟨hn,hy,hnn⟩ := plane_data hd' (by omega) hN
  have hp24 : 0 < 24*p := Nat.mul_pos (by decide) hp.pos
  have h := common_span_excess hp hs hB hm hn (by omega) hp24 hp24
    hx hmn hy hnn ⟨AlgEquiv.refl⟩
  rcases h with hiso | ⟨n,_,hnB,hex⟩
  · exact (inequivalent hbig hd hw hc.symm (Nat.prime_iff_prime_int.mp hp) hsize hiso).elim
  have hle : 4*(p:ℤ)*b ≤ d*(B:ℤ) := by
    by_contra! h
    have hsmall := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hnB (show 0 ≤ d by omega)) h
    exact (not_le_of_gt hex) (Set.ncard_le_ncard
      (shell_subset hbig hd hw hc.symm hsmall) (WitnessBridge.shell_finite hp.pos hn n))
  refine lt_of_le_of_ne hle ?_
  intro he
  have hp₀ : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have hpos : 0 < b := by linarith only [hd,hbig,sq_nonneg W]
  have hB₀ : 0 < (B:ℤ) := by
    apply pos_of_mul_pos_right _ (show 0 ≤ d by omega)
    rw [← he]
    exact mul_pos (by omega) hpos
  have hpd : (p:ℤ) ∣ d*(B:ℤ) := ⟨4*b, by rw [← he]; ring⟩
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hpd with h | h
  · have hdp := Int.le_of_dvd (show 0 < d by omega) h
    nlinarith only [hdp,hsize,hbig]
  · have hlt : 4*b < d := by nlinarith only [hd,hbig,hw.1,hw.2]
    linarith only [he,mul_lt_mul_of_pos_left hlt hp₀,
      mul_le_mul_of_nonneg_left (Int.le_of_dvd hB₀ h) (show 0 ≤ d by omega)]

private theorem span_ratio (hbig : 300 ≤ d) (hd : d = 24*b-W^2)
    (hw : 1 ≤ W ∧ W ≤ 6) (hsize : d^2 ≤ (p:ℤ))
    (hdiv : d ∣ (p:ℤ)+6*u^2-W*u*v+b*v^2)
    (hx : 0 < x) (hcut : (d:ℝ) ≤ (W:ℝ)^2*x) :
    1/6 + 1/(6*x) < (B:ℝ)/p := by
  have hl : 4*(p:ℝ)*b < (d:ℝ)*B := by
    exact_mod_cast long_span_lower hp hs hB hbig hd hw hsize hdiv
  have hd' : (d:ℝ) = 24*b-(W:ℝ)^2 := by exact_mod_cast hd
  have hdp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hpp : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  refine lt_of_le_of_lt (b := 4*(b:ℝ)/d) ?_ ?_
  · field_simp
    linarith only [hcut, congrArg (fun z : ℝ => z*x) hd']
  · rw [div_lt_div_iff₀ hdp hpp]
    linarith only [hl]

omit hp hs hB in
private theorem axis_size (hx : 0 < x) (hsize : (36*x)^2 ≤ (p:ℝ))
    (hd : 300 ≤ d) (hw : 1 ≤ W ∧ W ≤ 6) (hcut : (d:ℝ) < (W:ℝ)^2*x) :
    d^2 ≤ (p:ℤ) := by
  have hwp : 1 ≤ (W:ℝ) := by exact_mod_cast hw.1
  have hw' : (W:ℝ) ≤ 6 := by exact_mod_cast hw.2
  have h36 : (W:ℝ)^2 ≤ 36 := by nlinarith only [hwp,hw']
  have hle := hcut.le.trans (mul_le_mul_of_nonneg_right h36 hx.le)
  have hd₀ : (0:ℝ) ≤ d := by exact_mod_cast (show 0 ≤ d by omega)
  exact_mod_cast (pow_le_pow_left₀ hd₀ hle 2).trans hsize

theorem long_span_ratio_gt (hx : 0 < x) (hsize : (36*x)^2 ≤ (p:ℝ))
    (hl : LongCondition p x) : 1/6 + 1/(6*x) < (B:ℝ)/p := by
  obtain ⟨d,w,b,u,v,hbig,hd,hw,hcut,hdiv⟩ := hl
  exact span_ratio hp hs hB hbig hd hw (axis_size hx hsize hbig hw hcut) hdiv hx hcut.le

/-- The previous grid point gives a fixed positive margin for each x. -/
theorem long_span_exceeds (hx : 20 < x) (hsize : (36*x)^2 ≤ (p:ℝ))
    (hl : LongCondition p x) : 1/6 + 1/(6*previous x) < (B:ℝ)/p := by
  obtain ⟨d,w,b,u,v,hbig,hd,hw,hcut,hdiv⟩ := hl
  exact span_ratio hp hs hB hbig hd hw
    (axis_size (by linarith only [hx]) hsize hbig hw hcut) hdiv
    (previous_bounds hx).1 (previous_cut hw hcut)

end GrossCrossings.Directional.LongAxis

#print axioms GrossCrossings.Directional.LongAxis.long_span_lower
#print axioms GrossCrossings.Directional.LongAxis.long_span_ratio_gt
#print axioms GrossCrossings.Directional.LongAxis.long_span_exceeds
