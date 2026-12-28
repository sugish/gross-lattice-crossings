import GrossCrossings.Directional.PrimeOrbitCover

/-! # The critical scale on a dyadic prime population

The leading principal minor is itself one of the three short norms.
The finite cover may therefore restrict its modulus to (0,p).
-/
namespace GrossCrossings.Directional.PrimeOrbit

open CubicBox Arrival

noncomputable section

def minorD (M : ZMat) : ℤ := M 0 0 * M 1 1 - M 0 1 ^ 2

theorem Window.minor_eq {p : ℕ} {h : ℝ} {M : ZMat} (w : Window h p M) :
    minorD M = M.adjugate 2 2 := by
  rw [Matrix.adjugate_fin_three]
  change M 0 0 * M 1 1 - M 0 1 ^ 2 = M 0 0 * M 1 1 - M 0 1 * M 1 0
  rw [w.sym.apply 0 1,sq]

theorem Window.modulus {p : ℕ} {h : ℝ} {M : ZMat} (w : Window h p M)
    (hp : 64 ≤ p) (h0 : 0 ≤ h) (h1 : 4*h ≤ 1) :
    0 < minorD M ∧ minorD M < (p:ℤ) := by
  rw [w.minor_eq]
  exact ⟨w.pos _, by exact_mod_cast (w.upper 2).trans_lt (radiusSq_lt hp h0 h1)⟩

def threshold (t : ℝ) (p : ℕ) := t * (p : ℝ)^(-(2/7:ℝ))

open Classical in
def hits (n : ℕ) (t : ℝ) : Finset ℕ :=
  (population n).filter fun p => ShortGross (threshold t p) p

variable {n p : ℕ} {t : ℝ}

theorem mem_hits :
    p ∈ hits n t ↔ (p.Prime ∧ n < p ∧ p ≤ 2*n) ∧ ShortGross (threshold t p) p := by
  classical
  rw [hits,Finset.mem_filter,mem_population]

theorem threshold_le (hn : 64 ≤ n) (hnp : n < p) (ht : 0 ≤ t) :
    threshold t p ≤ threshold t n := by
  have hnr : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpr : (n:ℝ) ≤ p := by exact_mod_cast hnp.le
  apply mul_le_mul_of_nonneg_left _ ht
  rw [Real.rpow_neg (hnr.le.trans hpr), Real.rpow_neg hnr.le]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow hnr.le hpr (by norm_num : (0:ℝ) ≤ 2/7))

/-- The box estimate is needed only for the four parity classes.
The cover may include extra matrices and need not be permutation invariant. -/
theorem dyadic (hn : 64 ≤ n) (ht : 0 ≤ t) (h1 : 4 * threshold t n ≤ 1)
    (T : Finset ZMat)
    (hc : ∀ p ∈ population n, ∀ A, Window (threshold t p) p A →
      bit A 0 1 = true → 0 < minorD A → minorD A < (p:ℤ) → A ∈ T)
    {B : ℝ} (hb : ∀ x y, ((parityClass T x y).card : ℝ) ≤ B) :
    ((hits n t).card : ℝ) ≤ 7*B/24 := by
  have hscale (p) (h : p ∈ hits n t) :
      0 ≤ threshold t p ∧ 4 * threshold t p ≤ 1 := by
    refine ⟨by unfold threshold; positivity, ?_⟩
    exact (mul_le_mul_of_nonneg_left
      (threshold_le hn (mem_hits.mp h).1.2.1 ht) (by norm_num : (0:ℝ) ≤ 4)).trans h1
  refine uniform_bound ?_ hscale (fun _ h => (mem_hits.mp h).2) T ?_ hb
  · intro p h
    obtain ⟨hp,hp',_⟩ := (mem_hits.mp h).1
    exact ⟨hp,by omega⟩
  · intro p h A w hu
    obtain ⟨h0,hlt⟩ := hscale p h
    have hnp := (mem_hits.mp h).1.2.1
    have hm := w.modulus (by omega) h0 hlt
    exact hc p (mem_population.mpr (mem_hits.mp h).1) A w hu hm.1 hm.2

end
end GrossCrossings.Directional.PrimeOrbit
