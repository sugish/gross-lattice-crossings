import LawAP
import LawCompact

/-!
# A sufficient periodic approximation criterion for a weak prime law

Each accuracy can have its own modulus and its own starting prime. Only
one-class prime densities for the chosen moduli are used.
-/

noncomputable section
namespace LowerLaw
open Filter Topology MeasureTheory Set
open scoped Classical NNReal

def UnitApprox (z : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (m : ℕ) (h : NeZero m) (F : (ZMod m)ˣ → ℝ),
    @APUniform m h ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∃ u : (ZMod m)ˣ, (p : ZMod m) = u.val ∧ |z p - F u| ≤ η

/-- Extend a table on the unit classes by zero outside the units. -/
def unitTest {m : ℕ} [NeZero m] (F : (ZMod m)ˣ → ℝ) (p : ℕ) : ℝ :=
  ∑ u : (ZMod m)ˣ, if (p : ZMod m) = u.val then F u else 0

theorem unitTest_eq {m : ℕ} [NeZero m] (F : (ZMod m)ˣ → ℝ)
    {p : ℕ} {u : (ZMod m)ˣ} (hu : (p : ZMod m) = u.val) :
    unitTest F p = F u := by
  rw [unitTest, Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · simp [hu]
  · intro v _ hv
    have h : (p : ZMod m) ≠ v.val := fun h' => hv (Units.ext (h'.symm.trans hu))
    simp [h]

theorem unitTest_average {m : ℕ} [NeZero m] (F : (ZMod m)ˣ → ℝ) (X : ℕ) :
    primeAverage (unitTest F) X =
      ∑ u : (ZMod m)ˣ, apDensity (fun p => (p : ZMod m) = u.val) X * F u := by
  unfold primeAverage unitTest
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  have he : X.primesLE.filter (fun p : ℕ => (p : ZMod m) = u.val) =
      (Finset.range (X+1)).filter (fun p : ℕ => p.Prime ∧ (p : ZMod m) = u.val) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_range,
      Nat.lt_succ_iff, and_assoc]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, he, apDensity]
  rw [div_mul_eq_mul_div]
  let P (p : ℕ) := p.Prime ∧ (p : ZMod m) = u.val
  have unique (d e : DecidablePred P) :
      @Finset.filter ℕ P d (Finset.range (X+1)) = @Finset.filter ℕ P e (Finset.range (X+1)) :=
    congrArg (fun t : DecidablePred P => @Finset.filter ℕ P t (Finset.range (X+1)))
      (Subsingleton.elim d e)
  exact congrArg (fun s : Finset ℕ => (s.card : ℝ) * F u / Nat.primeCounting X) (unique _ _)

theorem unitTest_limit {m : ℕ} [NeZero m] (h : APUniform m) (F : (ZMod m)ˣ → ℝ) :
    Tendsto (primeAverage (unitTest F)) atTop
      (𝓝 (∑ u : (ZMod m)ˣ, (1 / (Fintype.card (ZMod m)ˣ : ℝ)) * F u)) := by
  have hl := tendsto_finsetSum Finset.univ (fun u _ => (h u).mul_const (F u))
  exact hl.congr' (Eventually.of_forall fun X => (unitTest_average F X).symm)

/-- An eventual pointwise error loses only a vanishing initial segment in
the prime average. The exceptional values need not obey a uniform bound. -/
theorem primeAverage_close {g h : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hgh : ∀ᶠ p : ℕ in atTop, p.Prime → |g p - h p| ≤ δ) :
    ∀ᶠ X : ℕ in atTop, dist (primeAverage g X) (primeAverage h X) < 2*δ := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 hgh
  let c (p : ℕ) := |g p - h p|
  let B := ∑ p ∈ Finset.range K, c p
  have hb : Tendsto (fun X : ℕ => B / Nat.primeCounting X) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat B).comp Nat.tendsto_primeCounting
  filter_upwards [hb.eventually (gt_mem_nhds hδ), eventually_ge_atTop 2] with X he hX
  have hπ : (0 : ℝ) < Nat.primeCounting X := by
    have hne : Nat.primeCounting X ≠ 0 := by
      rw [Ne, Nat.primeCounting_eq_zero_iff]
      omega
    exact_mod_cast Nat.pos_of_ne_zero hne
  have hfirst : ∑ p ∈ X.primesLE, (if p < K then c p else 0) ≤ B := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
    exact fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have hbnd : |∑ p ∈ X.primesLE, (g p - h p)| ≤ B + Nat.primeCounting X * δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ p ∈ X.primesLE, ((if p < K then c p else 0) + δ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        split
        · exact le_add_of_nonneg_right hδ.le
        · rename_i h'
          rw [zero_add]
          exact hK p (le_of_not_gt h') (Nat.prime_of_mem_primesLE hp)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          Nat.primesLE_card_eq_primeCounting]
        exact add_le_add_left hfirst _
  rw [Real.dist_eq, primeAverage, primeAverage, ← sub_div, ← Finset.sum_sub_distrib,
    abs_div, abs_of_pos hπ]
  refine (div_le_div_of_nonneg_right hbnd hπ.le).trans_lt ?_
  rw [add_div, mul_div_cancel_left₀ _ hπ.ne']
  change B / Nat.primeCounting X < δ at he
  linarith

theorem UnitApprox.bounded {z : ℕ → ℝ} (ha : UnitApprox z) :
    ∃ a b : ℝ, ∀ᶠ p : ℕ in atTop, p.Prime → z p ∈ Icc a b := by
  obtain ⟨m,hm,F,_,h⟩ := ha 1 one_pos
  let _ : NeZero m := hm
  let B := ∑ u : (ZMod m)ˣ, |F u|
  refine ⟨-(B + 1), B + 1, ?_⟩
  filter_upwards [h] with p hp
  intro hprime
  obtain ⟨u,_,hu⟩ := hp hprime
  have hF : |F u| ≤ B :=
    Finset.single_le_sum (f := fun v => |F v|) (fun _ _ => abs_nonneg _) (Finset.mem_univ u)
  obtain ⟨hl,hr⟩ := abs_le.mp hF
  obtain ⟨hl',hr'⟩ := abs_le.mp hu
  exact ⟨by linarith, by linarith⟩

theorem UnitApprox.cauchy {z : ℕ → ℝ} (ha : UnitApprox z)
    (f : ℝ → ℝ) {L : ℝ≥0} (hf : LipschitzWith L f) :
    CauchySeq (primeAverage (f ∘ z)) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let δ := ε / 6
  have hδ : 0 < δ := by unfold δ; positivity
  have hL : 0 < (L : ℝ) + 1 := by positivity
  obtain ⟨m,hm,F,hU,h⟩ := ha _ (div_pos hδ hL)
  let _ : NeZero m := hm
  let g := unitTest (f ∘ F)
  have hfg : ∀ᶠ p : ℕ in atTop, p.Prime → |(f ∘ z) p - g p| ≤ δ := by
    filter_upwards [h] with p hp
    intro hprime
    obtain ⟨u,hu,hb⟩ := hp hprime
    rw [show g p = f (F u) from unitTest_eq (f ∘ F) hu, Function.comp_apply, ← Real.dist_eq]
    apply (hf.dist_le_mul _ _).trans
    rw [Real.dist_eq]
    calc
      _ ≤ ((L : ℝ)+1) * |z p - F u| :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
      _ ≤ _ := by rw [mul_comm]; exact (le_div_iff₀ hL).mp hb
  obtain ⟨K,hK⟩ := eventually_atTop.mp (primeAverage_close hδ hfg)
  obtain ⟨J,hJ⟩ := Metric.cauchySeq_iff.mp (unitTest_limit hU (f ∘ F)).cauchySeq δ hδ
  refine ⟨max K J, fun X hX Y hY => ?_⟩
  obtain ⟨hXK,hXJ⟩ := max_le_iff.mp hX
  obtain ⟨hYK,hYJ⟩ := max_le_iff.mp hY
  refine (dist_triangle4 _ (primeAverage g X) (primeAverage g Y) _).trans_lt ?_
  have hm' : dist (primeAverage g X) (primeAverage g Y) < δ := hJ X hXJ Y hYJ
  have hr := hK Y hYK
  rw [dist_comm] at hr
  linarith only [hK X hXK, hm', hr, hδ, show ε = 6*δ by unfold δ; ring]

/-- Eventual uniform approximation by tables on prime residue classes
forces a weak limit for the empirical laws. -/
theorem UnitApprox.weak {z : ℕ → ℝ} (ha : UnitApprox z) :
    ∃ μ : ProbabilityMeasure ℝ, Tendsto (primeLaw z) atTop (𝓝 μ) := by
  obtain ⟨a,b,hz⟩ := ha.bounded
  exact weak_of_cauchy hz fun f _ hl => ha.cauchy f hl.choose_spec

end LowerLaw
end

#print axioms LowerLaw.unitTest_limit
#print axioms LowerLaw.primeAverage_close
#print axioms LowerLaw.UnitApprox.bounded
#print axioms LowerLaw.UnitApprox.cauchy
#print axioms LowerLaw.UnitApprox.weak
