import GrossCrossings.Directional.LensAvoid31
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace GrossCrossings.Directional.LensTagged37

private abbrev Params (E : Type*) := E × ℝ × ℝ × ℝ

/-- For a fixed smooth complex tag, conjugation combines both inverse
factors into a single real scalar. The tag may vanish away from the
points where avoidance is requested. -/
theorem dense {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (hdim : Module.finrank ℝ E + 3 < Module.finrank ℝ (F × F))
    (g : E × ℝ → F) (hg : ContDiff ℝ 1 g) (T : E → ℂ) (hT : ContDiff ℝ 1 T) :
    Dense {ab : F × F | ∀ (x : E) (t u : ℝ), t ≠ u → T x ≠ 0 →
      g (x, t) + T x • (ab.1 + t • ab.2) ≠ 0 ∨
      g (x, u) + T x • (ab.1 + u • ab.2) ≠ 0} := by
  let f (w : Params E) := Complex.conjCLE (T w.1) • (-g (w.1, w.2.1))
  let h (w : Params E) := Complex.conjCLE (T w.1) • (-g (w.1, w.2.2.1))
  let B (w : Params E) := w.2.2.2 • (f w - h w)
  let H (w : Params E) :=
    (w.2.2.2 • ((w.2.1 - w.2.2.1) • f w) - w.2.1 • B w, B w)
  have ht : ContDiff ℝ 1 (fun w : Params E => w.2.1) := contDiff_snd.fst
  have hu : ContDiff ℝ 1 (fun w : Params E => w.2.2.1) := contDiff_snd.snd.fst
  have hs : ContDiff ℝ 1 (fun w : Params E => w.2.2.2) := contDiff_snd.snd.snd
  have hv : ContDiff ℝ 1 (fun w : Params E => Complex.conjCLE (T w.1)) :=
    Complex.conjCLE.contDiff.comp (hT.comp contDiff_fst)
  have hf : ContDiff ℝ 1 f := hv.smul (hg.comp (contDiff_fst.prodMk ht)).neg
  have hh : ContDiff ℝ 1 h := hv.smul (hg.comp (contDiff_fst.prodMk hu)).neg
  have hB : ContDiff ℝ 1 B := hs.smul (hf.sub hh)
  have hH : ContDiff ℝ 1 H :=
    ((hs.smul ((ht.sub hu).smul hf)).sub (ht.smul hB)).prodMk hB
  have hd : Module.finrank ℝ (Params E) < Module.finrank ℝ (F × F) := by
    unfold Params
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
    exact hdim
  apply (hH.dense_compl_range_of_finrank_lt_finrank hd).mono
  rintro ⟨a, b⟩ hab x t u htu hz
  by_cases h₁ : g (x, t) + T x • (a + t • b) = 0
  · right
    intro h₂
    apply hab
    let r := Complex.normSq (T x)
    have hd' : (t - u) * r ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr htu) (Complex.normSq_pos.mpr hz).ne'
    let w : Params E := (x, t, u, ((t-u) * r)⁻¹)
    have aux (v : ℝ) (hv : g (x, v) + T x • (a + v • b) = 0) :
        Complex.conjCLE (T x) • (-g (x, v)) = r • (a + v • b) := by
      rw [eq_neg_of_add_eq_zero_left hv, neg_neg, Complex.conjCLE_apply, ← mul_smul,
        ← Complex.normSq_eq_conj_mul_self, Complex.coe_smul]
    have ht' : f w = r • (a + t • b) := aux t h₁
    have hu' : h w = r • (a + u • b) := aux u h₂
    have hb : B w = b := by
      change ((t-u) * r)⁻¹ • (f w - h w) = b
      rw [ht', hu', ← smul_sub, add_sub_add_left_eq_sub, ← sub_smul,
        ← mul_smul r, mul_comm r, inv_smul_smul₀ hd']
    refine ⟨w, ?_⟩
    change (((t-u) * r)⁻¹ • ((t-u) • f w) - t • B w, B w) = (a, b)
    rw [ht', hb, ← mul_smul (t-u), inv_smul_smul₀ hd', add_sub_cancel_right]
  · exact Or.inl h₁

#print axioms dense

end GrossCrossings.Directional.LensTagged37
