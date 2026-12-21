import MovingSeries
import FourierWeights

/-!
# The four common-cutoff series

The coefficients are indexed by distinct ordinates. Only the four row
bounds are required. The bound for their sum follows by the triangle
inequality. The cutoff of the approximating polynomial is chosen high
enough to retain a prescribed ordinate.
-/

noncomputable section
namespace GlueSeries

open MovingSeries UniformFourier Filter

def BinBound (F : ℝ → Finset ℝ) (b : ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → ∀ n:ℤ,
    BinTail.mass (F r) b n ≤ C * Real.log (2+|(n:ℝ)|) / (1+|(n:ℝ)|)

variable {F : ℝ → Finset ℝ} {b c : ℝ → ℂ}

theorem BinBound.add (h : BinBound F b) (h' : BinBound F c) :
    BinBound F (fun t => b t + c t) := by
  obtain ⟨C,hC,hb⟩ := h
  obtain ⟨D,hD,hc⟩ := h'
  refine ⟨C+D, add_nonneg hC hD, fun r hr n => ?_⟩
  rw [add_mul, add_div]
  refine le_trans ?_ (add_le_add (hb r hr n) (hc r hr n))
  unfold BinTail.mass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => norm_add_le _ _

theorem cApprox (hF : Truncations F) (hz : ∀ r : ℝ, 0 ≤ r → 0 ∉ F r)
    {γ : ℝ} (hγ : ∃ r : ℝ, 0 ≤ r ∧ γ ∈ F r) (h : BinBound F b) :
    ∃ V : ℝ, 0 < V ∧ CApprox (signal F b) b (Real.log 21) γ V := by
  obtain ⟨r,hr,hγr⟩ := hγ
  obtain ⟨C,hC,hb⟩ := h
  obtain ⟨V,hV,hE⟩ := MovingSeries.energy b hC hb
  refine ⟨V, hV, fun η hη => ?_⟩
  obtain ⟨R₀,hR₀,ha⟩ := MovingSeries.approx hF b hC hb hη
  let R := max R₀ r
  have hrR : r ≤ R := le_max_right _ _
  have hR := hr.trans hrR
  refine ⟨F R, hF.subset hr hrR hγr, hz R hR, hE R hR, ?_⟩
  filter_upwards [ha R (le_max_left _ _)] with L hL
  exact fun U hU => hL U ((Real.log_nonneg (by norm_num : (1:ℝ) ≤ 21)).trans hU)

variable {b₁ b₂ b₃ b₄ : ℝ → ℂ}

theorem sum_identity (F : ℝ → Finset ℝ)
    (hb : ∀ t, b t = b₁ t + b₂ t + b₃ t + b₄ t) :
    signal F b =
      fun u => signal F b₁ u + signal F b₂ u + signal F b₃ u + signal F b₄ u := by
  funext u
  simp only [signal,poly,hb,add_mul,Finset.sum_add_distrib]

theorem sum_bin (hb : ∀ t, b t = b₁ t + b₂ t + b₃ t + b₄ t)
    (h₁ : BinBound F b₁) (h₂ : BinBound F b₂) (h₃ : BinBound F b₃) (h₄ : BinBound F b₄) :
    BinBound F b := by
  rw [funext hb]
  exact ((h₁.add h₂).add h₃).add h₄


theorem BinBound.bounded (h : BinBound F b) (hF : Truncations F) :
    BoundedMean (signal F b) (Real.log 21) := by
  obtain ⟨C,hC,hm⟩ := h
  have hx := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 21)
  obtain ⟨M,hM,hu⟩ := signal_bound hF b hC hm
  refine ⟨fun U L hU _ => signal_integrable hF b U (U+L) (hx.trans hU),
    fun U L hU _ => signal_square_integrable hF b U (U+L) (hx.trans hU), M, hM, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  exact fun U hU => hu U L (hx.trans hU) hL

theorem sum_approx (hF : Truncations F) (hz : ∀ r : ℝ, 0 ≤ r → 0 ∉ F r)
    {γ : ℝ} (hγ : ∃ r : ℝ, 0 ≤ r ∧ γ ∈ F r)
    (hb : ∀ t, b t = b₁ t + b₂ t + b₃ t + b₄ t)
    (h₁ : BinBound F b₁) (h₂ : BinBound F b₂) (h₃ : BinBound F b₃) (h₄ : BinBound F b₄) :
    ∃ V : ℝ, 0 < V ∧ CApprox
      (total (signal F b₁) (signal F b₂) (signal F b₃) (signal F b₄))
      b (Real.log 21) γ V := by
  have h := cApprox hF hz hγ (sum_bin hb h₁ h₂ h₃ h₄)
  rw [sum_identity F hb] at h
  exact h

end GlueSeries

#print axioms GlueSeries.cApprox
#print axioms GlueSeries.sum_bin
#print axioms GlueSeries.sum_identity
#print axioms GlueSeries.BinBound.bounded
#print axioms GlueSeries.sum_approx
