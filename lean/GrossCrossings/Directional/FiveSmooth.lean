import GrossCrossings.Directional.FiveFrames
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-!
# Loss of smoothness at a one-sided onset

A left-hand analytic background and a nonzero right-hand leading coefficient
exclude a continuous derivative of order at most the ceiling of the exponent.
The argument only uses the leading limit. It does not differentiate an
asymptotic error. The nonzero coefficient and the asymptotic are inputs.
-/

namespace GrossCrossings.Directional.Five

open Filter Topology

variable {f g : ℝ → ℝ} {a c d : ℝ} {n : ℕ}

private theorem left_zero_deriv (hl : ∀ᶠ x in 𝓝[<] a, f x = 0) :
    ∀ᶠ x in 𝓝[<] a, deriv f x = 0 := by
  rw [eventually_nhdsWithin_iff] at hl ⊢
  filter_upwards [hl.eventually_nhds] with x h hx
  have he : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h, isOpen_Iio.mem_nhds hx] with y hy hya
    exact hy hya
  rw [he.deriv_eq, deriv_const]

private theorem left_zero_all (hl : ∀ᶠ x in 𝓝[<] a, f x = 0) (m : ℕ) :
    ∀ᶠ x in 𝓝[<] a, iteratedDeriv m f x = 0 := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using hl
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact left_zero_deriv ih

/-- A finite order of smoothness at a two-sided boundary suffices.
The function can vanish just locally to the left. -/
theorem left_zero_taylor (hf : ContDiffAt ℝ n f a) (hl : ∀ᶠ x in 𝓝[<] a, f x = 0) :
    Tendsto (fun x => f x / (x-a)^n) (𝓝[>] a) (𝓝 0) := by
  obtain ⟨s,hs,hf'⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hs
  let U := Metric.ball a ε
  have ho : IsOpen U := Metric.isOpen_ball
  have ha : a ∈ U := Metric.mem_ball_self hε
  have hu : U ∈ 𝓝 a := ho.mem_nhds ha
  have hc : ContDiffOn ℝ n f U := hf'.mono hsub
  have hj (m : ℕ) (hm : m ≤ n) : iteratedDerivWithin m f U a = 0 := by
    have hmn : (m : WithTop ℕ∞) ≤ n := by exact_mod_cast hm
    have ht : ContinuousAt (iteratedDerivWithin m f U) a :=
      (hc.continuousOn_iteratedDerivWithin hmn ho.uniqueDiffOn).continuousAt hu
    have hlim : Tendsto (iteratedDerivWithin m f U) (𝓝[<] a) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [left_zero_all hl m, mem_nhdsWithin_of_mem_nhds hu] with x hx hU
      exact (iteratedDerivWithin_of_isOpen ho hU).trans hx |>.symm
    exact tendsto_nhds_unique (ht.tendsto.mono_left nhdsWithin_le_nhds) hlim
  have hz (m : ℕ) (hm : m ≤ n) (x : ℝ) : taylorWithinEval f m U a x = 0 := by
    induction m with
    | zero =>
      rw [taylor_within_zero_eval]
      simpa using hj 0 hm
    | succ m ih =>
      rw [taylorWithinEval_succ, ih (Nat.le_of_succ_le hm), hj _ hm, smul_zero, add_zero]
  have ht := (taylor_isLittleO (convex_ball a ε) ha hc).tendsto_div_nhds_zero
  rw [nhdsWithin_eq_nhds.mpr hu] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards with x
  rw [show taylorWithinEval f n (Metric.ball a ε) a x = 0 from hz n le_rfl x, sub_zero]

/-- A smaller exponent still gives zero after dividing by its power. -/
theorem left_zero_rpow (hf : ContDiffAt ℝ n f a) (hl : ∀ᶠ x in 𝓝[<] a, f x = 0)
    (hd : d ≤ n) : Tendsto (fun x => f x / (x-a)^d) (𝓝[>] a) (𝓝 0) := by
  have hx : Tendsto (fun x => x - a) (𝓝[>] a) (𝓝 0) := by
    simpa only [sub_self,id_eq] using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := a) (s := Set.Ioi a))).sub_const a
  have ht := (left_zero_taylor hf hl).mul
    (hx.rpow_const (Or.inr (sub_nonneg.mpr hd)))
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx'
  have hp : 0 < x-a := sub_pos.mpr hx'
  rw [Real.rpow_sub hp, Real.rpow_natCast, div_mul_div_cancel₀ (pow_ne_zero n hp.ne')]

/-- If the left-hand analytic branch is continued across the threshold,
a genuine one-sided term of order at most `n` forbids local C^n regularity. -/
theorem onset_obstruction (hg : AnalyticAt ℝ g a)
    (hl : f =ᶠ[𝓝[<] a] g)
    (hr : Tendsto (fun x => (f x - g x) / (x-a)^d) (𝓝[>] a) (𝓝 c))
    (hc : c ≠ 0) (hd : d ≤ n) : ¬ ContDiffAt ℝ n f a ∧ ¬ AnalyticAt ℝ f a := by
  have h : ¬ ContDiffAt ℝ n f a := by
    intro hf
    apply hc
    refine tendsto_nhds_unique hr (left_zero_rpow (hf.sub hg.contDiffAt) ?_ hd)
    exact hl.mono fun _ he => sub_eq_zero.mpr he
  exact ⟨h, fun ha => h ha.contDiffAt⟩

noncomputable def onsetDegree : Shape → ℝ
  | .B => 7 / 2
  | .T | .Q => 4
  | .D => 9 / 2
  | .K => 5

def excludedOrder : Shape → ℕ
  | .B | .T | .Q => 4
  | .D | .K => 5

theorem onset_rounding (k : Shape) :
    (excludedOrder k : ℝ) - 1 < onsetDegree k ∧ onsetDegree k ≤ excludedOrder k := by
  cases k <;> norm_num [excludedOrder, onsetDegree]

theorem five_onsets (k : Shape) (hg : AnalyticAt ℝ g a)
    (hl : f =ᶠ[𝓝[<] a] g)
    (hr : Tendsto (fun x => (f x - g x) / (x-a)^(onsetDegree k)) (𝓝[>] a) (𝓝 c))
    (hc : c ≠ 0) :
    ¬ ContDiffAt ℝ (excludedOrder k) f a ∧ ¬ AnalyticAt ℝ f a :=
  onset_obstruction hg hl hr hc (onset_rounding k).2

/-- The row index is zero-based, in the order of the three equations
in `corrections`. The proper-flat terms are kept separate. -/
def correctionCoefficient (j : Fin 3) (k : Shape) : ℤ :=
  match j, k with
  | 0, .B | 0, .D => 1
  | 0, _ => -1
  | 1, .B => -2
  | 1, .T | 1, .Q => 3
  | 1, .D => -4
  | 1, .K => 5
  | _, .B => 1
  | _, .T => -2
  | _, .Q => -3
  | _, .D => 4
  | _, .K => -6

def correctionSum (s : List Vec) (j : Fin 3) : ℤ :=
  (models.map fun k => correctionCoefficient j k * (count s k : ℤ)).sum

theorem correction_rows {s : List Vec} (hs : s ∈ configs) :
    (s.length : ℤ) - planeExcess s + correctionSum s 0 = 1 ∧
    ((planes s).length : ℤ) + correctionSum s 1 = 1 ∧ correctionSum s 2 = 1 := by
  have hh := corrections hs
  simp [correctionSum, models, correctionCoefficient]
  omega

/-- Normalization by the order of the integral stabilizer. -/
noncomputable def normalizedCoefficient (j : Fin 3) (k : Shape) : ℝ :=
  (correctionCoefficient j k : ℝ) / (stabilizer k : ℝ)

theorem normalized_ne (j : Fin 3) (k : Shape) : normalizedCoefficient j k ≠ 0 := by
  have hc : correctionCoefficient j k ≠ 0 := by
    fin_cases j <;> cases k <;> decide +kernel
  have hs : stabilizer k ≠ 0 := by
    have ht := orders
    simp [models] at ht
    cases k <;> omega
  exact div_ne_zero (by exact_mod_cast hc) (by exact_mod_cast hs)

/-- Each of the three correction rows detects the given threshold, provided
the corresponding mark has the indicated leading limit and the remaining
terms form an analytic germ. No smoothness of the mark is assumed. -/
theorem five_normalized_onsets (k : Shape) (j : Fin 3)
    {mark : ℝ → ℝ} (hg : AnalyticAt ℝ g a)
    (he : ∀ᶠ x in 𝓝 a, f x = g x + normalizedCoefficient j k * mark x)
    (hl : ∀ᶠ x in 𝓝[<] a, mark x = 0)
    (hr : Tendsto (fun x => mark x / (x-a)^(onsetDegree k)) (𝓝[>] a) (𝓝 c))
    (hc : c ≠ 0) :
    ¬ ContDiffAt ℝ (excludedOrder k) f a ∧ ¬ AnalyticAt ℝ f a := by
  refine five_onsets k hg ?_ ?_ (mul_ne_zero (normalized_ne j k) hc)
  · filter_upwards [he.filter_mono nhdsWithin_le_nhds, hl] with x h hx
    rw [h, hx, mul_zero, add_zero]
  · refine (hr.const_mul (normalizedCoefficient j k)).congr' ?_
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with x h
    rw [h, add_sub_cancel_left, mul_div_assoc]

end GrossCrossings.Directional.Five
