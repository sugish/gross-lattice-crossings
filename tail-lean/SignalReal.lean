import ExplicitInput
import ResidueCount

/-!
# The combined signal is real

All conjugate zeros are paired on the common finite spectrum. There is
no assumption that individual zeros are simple or disjoint.
-/

noncomputable section
namespace SignalReal

open GrossTail24 Multiplicity24
open scoped ComplexConjugate

def Sym : Prop := ∀ (χ : GrossTail24.Char24) (t : ℝ),
  analyticOrderNatAt (entireL χ) (Multiplicity24.point (-t)) =
    analyticOrderNatAt (entireL χ) (Multiplicity24.point t)

theorem neg_mem (h : Sym) {t r : ℝ} (ht : t ∈ Spectrum.F r) :
    -t ∈ Spectrum.F r := by
  obtain ⟨hle,hne,z,hz,h0,h1,χ,hχ⟩ := Spectrum.mem_iff.mp ht
  have ho : analyticOrderNatAt (entireL χ) z ≠ 0 :=
    fun he => (tendsto_sub_mul_logDeriv_entireL χ (s := z)).1.mp he hχ
  have he : point t = z := hz ▸ Height24.line χ h0 h1 ho
  refine Spectrum.mem_iff.mpr ⟨by simpa using hle, neg_ne_zero.mpr hne, point (-t),
    im_point _, by rw [re_point]; norm_num, by rw [re_point]; norm_num, χ, ?_⟩
  by_contra hc
  have hh := (tendsto_sub_mul_logDeriv_entireL χ (s := point (-t))).1.mpr hc
  rw [h χ t, he] at hh
  exact ho hh

theorem m_neg (h : Sym) (t : ℝ) (i : Fin 4) : m (-t) i = m t i := by
  unfold Sym at h
  simp only [m, Multiplicity24.multiplicity, h]

theorem phase_neg (d : ℕ) (t : ℝ) : conj (phase d t) = phase d (-t) := by
  unfold phase
  rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_neg]
  congr 1
  ring

theorem amplitude_neg (h : Sym) (t : ℝ) : conj (amplitude t) = amplitude (-t) := by
  simp [amplitude, phase_neg, m_neg h, map_ofNat]

theorem point_neg (t : ℝ) : conj (point t) = point (-t) := by
  simp [point, map_ofNat]

theorem b_neg (h : Sym) (t : ℝ) : conj (ResidueCount.b t) = ResidueCount.b (-t) := by
  simp [ResidueCount.b, Multiplicity24.identity, amplitude_neg h, point_neg, map_ofNat]

theorem poly_real (h : Sym) (r u : ℝ) :
    conj (UniformFourier.poly (Spectrum.F r) ResidueCount.b u) =
      UniformFourier.poly (Spectrum.F r) ResidueCount.b u := by
  unfold UniformFourier.poly
  rw [map_sum]
  refine Finset.sum_bij (i := fun t _ => -t) (fun _ ht => neg_mem h ht)
    (fun _ _ _ _ he => neg_injective he) (fun t ht => ⟨-t,neg_mem h ht,neg_neg t⟩) ?_
  intro t ht
  rw [map_mul,b_neg h,UniformFourier.conj_wave]

theorem real (h : Sym) (u : ℝ) :
    ((MovingSeries.signal Spectrum.F ResidueCount.b u).re : ℂ) =
      MovingSeries.signal Spectrum.F ResidueCount.b u :=
  Complex.conj_eq_iff_re.mp (poly_real h _ u)

#print axioms real
end SignalReal
end
