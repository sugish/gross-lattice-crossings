import GrossCrossings.Directional.SignFiberMovingLaw
import GrossCrossings.Directional.SignFiberEdgeSharp

/-!
# A common rate after changing the radius and conditioning the sample

All estimates are absolute. Thus the same argument also works when Q
diverges slowly and the upper endpoint test moves with the order.
-/

namespace GrossCrossings.Directional.SignFiberMovingCost

open MeasureTheory Filter Topology Real Set SignFiberMoving SignFiberMovingLaw
  SignFiberExperiment SignFiberTransfer

noncomputable section

variable {r : ℕ} {Q τ d e tail δ x : ℝ}

/-- The factor 88 includes the normalization of the retained sample. -/
theorem small_cost (hx : 0 < x) (hx' : x ≤ 1 / 2)
    (hr : r * x ≤ 1) (hq : Q * x ≤ 1) (hq' : 0 ≤ Q)
    (ht : τ ≤ x ^ 2) (hd : d ≤ x ^ 2) (he : e ≤ x ^ 2)
    (ho : tail ≤ x ^ 2) (hf : δ ≤ x ^ 2) :
    2 * r * τ ≤ 1 ∧ cost r Q τ d e tail δ ≤ 88 * x := by
  have hs : x ^ 2 ≤ x := by nlinarith
  have hr' : r * τ ≤ x := calc
    _ ≤ (r : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ x := by nlinarith [mul_le_mul_of_nonneg_right hr hx.le]
  have hb (y : ℝ) (hy : y ≤ x ^ 2) : Q * y ≤ x := calc
    _ ≤ Q * x ^ 2 := mul_le_mul_of_nonneg_left hy hq'
    _ ≤ x := by nlinarith [mul_le_mul_of_nonneg_right hq hx.le]
  have hh : 1/2 ≤ 1 - δ := by linarith
  refine ⟨by linarith, ?_⟩
  unfold cost SignFiberRadius.loss
  rw [div_le_iff₀ (by linarith : 0 < 1 - δ)]
  linarith [hb _ ht, hb _ hf, mul_le_mul_of_nonneg_left hh hx.le]

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {ρ : Measure Ω} {E : Sample Ω k}

def Budget (ρ : Measure Ω) (E : Sample Ω k) (r : ℕ) (Q a x : ℝ) : Prop :=
  ∃ (μ ν : Measure Ω) (κ : Ω → Measure Ω) (L U : Sample Ω k) (R C D : Set Ω)
      (τ d e tail δ : ℝ), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ y, IsProbabilityMeasure (κ y)) ∧ ρ = retained μ R ∧
      0 ≤ τ ∧ Inputs μ ν κ E L U R C D r Q τ d e tail δ a ∧
      τ ≤ x^2 ∧ d ≤ x^2 ∧ e ≤ x^2 ∧ tail ≤ x^2 ∧ δ ≤ x^2

theorem Budget.certificate {a : ℝ} (h : Budget ρ E r Q a x)
    (hx : 0 < x) (hx' : x ≤ 1 / 2)
    (hr : r * x ≤ 1) (hq : Q * x ≤ 1) (hq' : 0 ≤ Q) :
    Certificate ρ E r Q a (88 * x) := by
  obtain ⟨μ,ν,κ,L,U,R,C,D,τ,d,e,tail,δ,hμ,hν,hκ,hρ,ht,hi,h₁,h₂,h₃,h₄,h₅⟩ := h
  obtain ⟨hs,hc⟩ := small_cost hx hx' hr hq hq' h₁ h₂ h₃ h₄ h₅
  exact ⟨μ,ν,κ,L,U,R,C,D,τ,d,e,tail,δ,hμ,hν,hκ,hρ,ht,hs,hi,hc⟩

section Sequence

variable {Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω' n)]
    {P : ∀ n, Measure (Ω' n)} {m R l : ℕ → ℕ} {S : ∀ n, Sample (Ω' n) (l n)}
    {q : ℕ → ℝ}

def Plans (P : ∀ n, Measure (Ω' n)) (S : ∀ n, Sample (Ω' n) (l n))
    (m R : ℕ → ℕ) (q : ℕ → ℝ) : Prop :=
  ∀ b : ℝ, 0 ≤ b → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n in atTop, (R n : ℝ) * exp (-c * m n) ≤ 1 ∧
      q n * exp (-c * m n) ≤ 1 ∧ 0 ≤ q n ∧
      ∀ a ∈ Icc (0 : ℝ) b, Budget (P n) (S n) (R n) (q n) a (exp (-c * m n))

theorem Plans.uniform (h : Plans P S m R q) (hm : Tendsto m atTop atTop) :
    Uniform P S R q := by
  intro b hb
  obtain ⟨c,hc,hb'⟩ := h b hb
  have ht : Tendsto (fun n => exp (-c * m n)) atTop (𝓝 0) := by
    simp only [neg_mul]
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc
      (tendsto_natCast_atTop_atTop.comp hm)))
  refine ⟨_, show Tendsto (fun n => 88 * exp (-c * m n)) atTop (𝓝 0) from
    by simpa using ht.const_mul 88, ?_⟩
  filter_upwards [hb',ht.eventually_le_const (by norm_num : (0 : ℝ) < 1/2)] with n hn hs
  exact fun a ha => (hn.2.2.2 a ha).certificate (exp_pos _) hs hn.1 hn.2.1 hn.2.2.1

end Sequence
end
end GrossCrossings.Directional.SignFiberMovingCost
