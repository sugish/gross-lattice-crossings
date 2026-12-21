import GrossCrossings.Directional.LongAxis
import GrossCrossings.Directional.MatrixSpectrum

/-!
# A long-axis obstruction for the actual matrix maximum

The pair from `LongAxis` has identical restrictions to the plane x = 0.
The shells in the first member embed in the second until an off-plane
vector can occur. This proves the lower bound without locating the first
excess or choosing between tied off-plane directions.
-/

namespace GrossCrossings.Directional.LongAxis

variable {p B : ℕ} {d b W u v c n : ℤ}

private theorem admissible_base (hd : 0 < 24*b-W^2)
    (hdet : (base b W u v c).det = 2*(p:ℤ)) :
    Admissible p (base b W u v c) := by
  refine ⟨hdet, ⟨c,6,W,b,v,u,rfl⟩, Or.inl ⟨by change (0:ℤ) < 12; decide, ?_⟩⟩
  simp only [base, Matrix.adjugate_fin_three, Matrix.cons_val, Matrix.of_apply]
  linarith only [hd]

/-- Every primitive shell of the first member below the projected
threshold is a subset of the corresponding shell of its mate. -/
theorem shell_subset (hbig : 300 ≤ d) (hd : d = 24*b-W^2) (hw : 1 ≤ W ∧ W ≤ 6)
    (hc : d*c = (p:ℤ)+6*u^2-W*u*v+b*v^2) (hn : d*n < 4*(p:ℤ)*b) :
    WitnessBridge.shell (base b W u v c) n ⊆
      WitnessBridge.shell (mate b W u v c) n := by
  rintro ⟨x,y,z⟩ ⟨hprim,hval⟩
  change norm (base b W u v c) x y z = n at hval
  by_cases hx : x = 0
  · subst x
    obtain ⟨h₁,h₂⟩ := plane hd u v c y z
    exact ⟨hprim, h₂.trans (h₁.symm.trans hval)⟩
  have hm : b ≤ sixForm b W x y := by
    rcases layer_gap hbig hd hw hx y with ⟨_,_,he⟩ | he <;> omega
  have h := expand hd hc x y z
  rw [hval] at h
  exfalso
  linarith only [hn, h, mul_le_mul_of_nonneg_left hm (show 0 ≤ 4*(p:ℤ) by omega),
    sq_nonneg (d*z+(W*u-2*b*v)*x+(W*v-12*u)*y)]

/-- Any valid cutoff for all directed pairs must reach the projection. -/
theorem cover_lower (hp : p.Prime) (hbig : 300 ≤ d) (hd : d = 24*b-W^2)
    (hw : 1 ≤ W ∧ W ≤ 6) (hsize : d^2 ≤ (p:ℤ))
    (hdiv : d ∣ (p:ℤ)+6*u^2-W*u*v+b*v^2) (hcover : WeakCovers p B) :
    4*(p:ℤ)*b ≤ d*(B:ℤ) := by
  obtain ⟨c,hc⟩ := hdiv
  obtain ⟨hM,hN,_⟩ := completions hd hc.symm
  have hm := admissible_base (by omega) hM
  have hn : Admissible p (mate b W u v c) := by
    unfold mate at hN ⊢
    exact admissible_base (by linarith only [hd,hbig]) hN
  rcases hcover _ _ hm hn with hiso | ⟨n,_,hnB,hex⟩
  · exact (inequivalent hbig hd hw hc.symm (Nat.prime_iff_prime_int.mp hp) hsize hiso).elim
  by_contra! h
  have hsmall := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hnB (show 0 ≤ d by omega)) h
  exact (not_le_of_gt hex) (Set.ncard_le_ncard
    (shell_subset hbig hd hw hc.symm hsmall) (WitnessBridge.shell_finite hp.pos hn n))

/-- Equality would force p to divide either the short axis or the
maximum. Both are positive and strictly smaller than p. -/
theorem matrix_lower (hp : p.Prime) (hlarge : 138240 ≤ p)
    (hbig : 300 ≤ d) (hd : d = 24*b-W^2) (hw : 1 ≤ W ∧ W ≤ 6)
    (hsize : d^2 ≤ (p:ℤ)) (hdiv : d ∣ (p:ℤ)+6*u^2-W*u*v+b*v^2) :
    4*(p:ℤ)*b < d*(matrixMaximum p:ℤ) := by
  refine lt_of_le_of_ne (cover_lower hp hbig hd hw hsize hdiv (matrix_cover hp hlarge)) ?_
  intro he
  have hpos : 0 < b := by linarith only [hd,hbig,sq_nonneg W]
  have hB : 0 < (matrixMaximum p:ℤ) := by
    apply pos_of_mul_pos_right _ (show 0 ≤ d by omega)
    rw [← he]
    exact mul_pos (by omega) hpos
  have hpd : (p:ℤ) ∣ d*(matrixMaximum p:ℤ) := ⟨4*b, by rw [← he]; ring⟩
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hpd with h | h
  · have hdp := Int.le_of_dvd (show 0 < d by omega) h
    nlinarith only [hdp,hsize,hbig]
  · have := Int.le_of_dvd hB h
    have := matrix_half hp hlarge
    omega

/-- Equality at the *limiting* threshold also excludes the observed
closed event. Thus a test for the empirical CDF uses an inclusive cutoff. -/
theorem matrix_ratio_gt (hp : p.Prime) (hlarge : 138240 ≤ p)
    (hbig : 300 ≤ d) (hd : d = 24*b-W^2) (hw : 1 ≤ W ∧ W ≤ 6)
    (hsize : d^2 ≤ (p:ℤ)) (hdiv : d ∣ (p:ℤ)+6*u^2-W*u*v+b*v^2)
    {x : ℝ} (hx : 0 < x) (hcut : (d:ℝ) ≤ (W:ℝ)^2*x) :
    1/6 + 1/(6*x) < primeRatio matrixMaximum p := by
  have hl : 4*(p:ℝ)*b < (d:ℝ)*matrixMaximum p := by
    exact_mod_cast matrix_lower hp hlarge hbig hd hw hsize hdiv
  have hd' : (d:ℝ) = 24*b-(W:ℝ)^2 := by exact_mod_cast hd
  have hdp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hpp : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  refine lt_of_le_of_lt (b := 4*(b:ℝ)/d) ?_ ?_
  · field_simp
    linarith only [hcut, congrArg (fun z : ℝ => z*x) hd']
  · rw [primeRatio, div_lt_div_iff₀ hdp hpp]
    linarith only [hl]

end GrossCrossings.Directional.LongAxis
