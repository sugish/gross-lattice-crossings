import Multiplicity24

/-!
# Conjugation and the common height parameter at level 24

The values of every character are real. The symmetry of L-series in their
half-plane of absolute convergence passes to the entire pole-removed
functions by analytic continuation. Taking the logarithmic derivative and
the punctured residue limit preserves every order, including repeated zeros.
-/

noncomputable section
namespace OrderSymmetry

open GrossTail24 DirichletCharacter Filter Topology Multiplicity24
open scoped ComplexConjugate

theorem char_real (χ : Char24) (a : ZMod 24) : conj (χ a) = χ a := by
  by_cases hu : IsUnit a
  · have hs : a * a = 1 := by
      have table : ∀ m : Fin 24, m.val.Coprime 24 → (m.val * m.val) % 24 = 1 := by decide
      rw [← ZMod.natCast_zmod_val a] at hu ⊢
      rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
      exact table ⟨a.val, ZMod.val_lt _⟩ ((ZMod.isUnit_iff_coprime a.val 24).mp hu)
    have hχ : (χ a)^2 = 1 := by rw [sq, ← map_mul, hs, map_one]
    rcases sq_eq_one_iff.mp hχ with h|h <;> simp [h]
  · simp [χ.map_nonunit hu]

theorem series (χ : Char24) (s : ℂ) (hs : 1 < s.re) :
    conj (LFunction χ (conj s)) = LFunction χ s := by
  have hc : 1 < (conj s).re := by simpa using hs
  rw [χ.LFunction_eq_LSeries hc, χ.LFunction_eq_LSeries hs, LSeries, LSeries, Complex.conj_tsum]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have ha : (n : ℂ).arg ≠ Real.pi := by rw [Complex.natCast_arg]; exact Real.pi_pos.ne
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀, char_real,
    Complex.cpow_conj _ _ ha]
  simp

theorem entire_conj (χ : Char24) : conj ∘ entireL χ ∘ conj = entireL χ := by
  have h : Differentiable ℂ (conj ∘ entireL χ ∘ conj) :=
    fun z => differentiableAt_conj_conj_iff.mpr (analyticAt_entireL χ (conj z)).differentiableAt
  have h' : AnalyticOnNhd ℂ (entireL χ) Set.univ := fun z _ => analyticAt_entireL χ z
  apply (show AnalyticOnNhd ℂ _ Set.univ from fun z _ => h.analyticAt z).eq_of_eventuallyEq h'
    (z₀ := 2)
  filter_upwards [(Complex.isOpen_re_gt 1).mem_nhds (by simp : 1 < (2:ℂ).re)] with z hz
  change 1 < z.re at hz
  change conj (entireL χ (conj z)) = entireL χ z
  have hne : z ≠ 1 := fun e => by simp [e] at hz
  have hc : conj z ≠ 1 := by
    intro e
    exact (ne_of_gt hz) (by simpa using congrArg Complex.re e)
  by_cases hc1 : χ = 1
  · subst χ
    have hL := series (1 : Char24) z hz
    rw [entireL, ite_eq_left rfl, LFunctionTrivChar₁, Function.update_of_ne hc,
      Function.update_of_ne hne, map_mul, map_sub, map_one]
    simpa [LFunctionTrivChar] using congrArg (fun w : ℂ => (z - 1) * w) hL
  · rw [entireL, ite_eq_right hc1]
    exact series χ z hz

theorem logDeriv_conj (χ : Char24) (s : ℂ) :
    conj (logDeriv (entireL χ) (conj s)) = logDeriv (entireL χ) s := by
  have hd : conj ∘ deriv (entireL χ) ∘ conj = deriv (entireL χ) := by
    rw [← deriv_conj_conj, entire_conj]
  rw [logDeriv_apply, logDeriv_apply, map_div₀,
    show conj (deriv (entireL χ) (conj s)) = _ from congrFun hd s,
    show conj (entireL χ (conj s)) = _ from congrFun (entire_conj χ) s]

theorem order_conj (χ : Char24) (s : ℂ) :
    analyticOrderNatAt (entireL χ) (conj s) = analyticOrderNatAt (entireL χ) s := by
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝[≠] s) (𝓝[≠] (conj s)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_conj.tendsto s).mono_left
      nhdsWithin_le_nhds, ?_⟩
    exact eventually_nhdsWithin_of_forall fun z hz he =>
      hz (show z = s from (starRingEnd ℂ).injective he)
  have hc' := (tendsto_sub_mul_logDeriv_entireL χ (s := conj s)).2.comp hc
  have hs : Tendsto (fun z => (z - s) * logDeriv (entireL χ) z)
      (𝓝[≠] s) (𝓝 (analyticOrderNatAt (entireL χ) (conj s) : ℂ)) := by
    simpa only [Function.comp_def, map_mul, map_sub, starRingEnd_self_apply, logDeriv_conj,
      add_zero, map_natCast] using (Complex.continuous_conj.tendsto _).comp hc'
  have eq := tendsto_nhds_unique hs (tendsto_sub_mul_logDeriv_entireL χ (s := s)).2
  simpa using eq

theorem point_neg (t : ℝ) : point (-t) = conj (point t) := by
  apply Complex.ext <;> simp

theorem symm (χ : Char24) (t : ℝ) : analyticOrderNatAt (entireL χ) (point (-t)) =
    analyticOrderNatAt (entireL χ) (point t) := by
  rw [point_neg, order_conj]

end OrderSymmetry
end

#print axioms OrderSymmetry.char_real
#print axioms OrderSymmetry.entire_conj
#print axioms OrderSymmetry.order_conj
#print axioms OrderSymmetry.symm
