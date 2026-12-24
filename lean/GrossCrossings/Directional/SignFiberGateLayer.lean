import GrossCrossings.Directional.SignFiberGateSplit
import GrossCrossings.Directional.SignFiberGateOverlap
import GrossCrossings.Directional.SignFiberGateSum
import GrossCrossings.Directional.SignFiberDyadicTilt

/-!
# Integrating the exact free-sign layer

Disintegrating the joint threshold probability commutes with the
shortest-length integral. The total mass of the layer is the untilted
coefficient b_k when the local probabilities are 1/(v_i+1).
-/

namespace GrossCrossings.Directional.SignFiberGateLayer

open Real MeasureTheory Finset SignFiberGrid SignFiberTilt SignFiberDiskEvent
  SignFiberVerticalPattern SignFiberPins SignFiberHaarPair SignFiberGateSplit SignFiberGateSum
open scoped Classical

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mass_law (a : ι → ℝ) (k : ℕ) :
    (∑ J : Layer ι k, mass univ a J.val) = SignFiberDyadicTilt.law univ a k := by
  have hset : (univ : Finset ι).powersetCard k =
      ((univ : Finset ι).powerset.filter (fun J => J.card = k)) := by
    ext J
    simp only [mem_filter, mem_powerset, mem_powersetCard]
  rw [sum_coe_sort ((univ : Finset ι).powersetCard k) (mass univ a), hset]
  rfl

/-- Only the local free probabilities enter here. -/
theorem mass_sum (N : ι → ℕ) (k : ℕ) (v : ι → ℝ)
    (h : ∀ i, probability N i = 1 / (v i + 1)) :
    (∑ J : Layer ι k, mass univ (probability N) J.val) =
      SignFiberDyadicTilt.b univ v k := by
  have he : probability N = prob v 1 := funext h
  rw [mass_law, he]
  rfl

/-- The prime-list specialization also covers input order four over two. -/
theorem mass_prime (a m k : ℕ) :
    (∑ J : Layer (Fin m) k, mass univ (probability (SignFiberPrime.orders a m)) J.val) =
      SignFiberDyadicTilt.b univ (fun i : Fin m => (SignFiberPrime.q a i.val : ℝ)) k :=
  mass_sum _ _ _ (SignFiberPrime.probability_eq a)

/-- Integral of an arbitrary finite mixture of bounded measurable tests. -/
theorem weighted_integral {α : Type*} [Fintype α] (u : ℝ)
    (w : α → ℝ) (f : α → ℝ → ℝ)
    (hf : ∀ i, Measurable (f i)) (hb : ∀ i s, |f i s| ≤ 1) :
    I u (fun s => ∑ i, w i * f i s) = ∑ i, w i * I u (f i) := by
  have hi : ∀ i ∈ (univ : Finset α),
      IntervalIntegrable (fun s => w i * (6*s/π * f i s)) volume 0 (u*4) :=
    fun i _ => (SignFiberGateSum.integrable u (hf i) (hb i)).const_mul (w i)
  unfold I
  calc
    _ = ∫ s in (0:ℝ)..u*4, ∑ i, w i * (6*s/π * f i s) := by
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum hi]
      exact sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _

theorem rows_bound (N : ι → ℕ) (J : Finset ι) (o : ↥Jᶜ)
    (s β u t₁ t₂ : ℝ) (n : ℕ) :
    |rowsMean N J o s β u t₁ t₂ n| ≤ 1 := by
  let f (q : ↥(event N J)) : ℝ :=
    if n ≤ ∑ σ ∈ pins o, (diskHits N J σ q.val s β u t₁ t₂).card then 1 else 0
  have hh := mean_bound f (by intro q; unfold f; split <;> simp)
  rw [Fintype.card_coe] at hh
  exact (abs_of_nonneg hh.1).le.trans hh.2

/-- An arbitrary measurable variation of the shear and two-torsion shift
is permitted. The pin for each external block can also be chosen freely. -/
theorem moving (N : ι → ℕ) (hN : ∀ i, 0 < N i) (i : ι)
    {β t₁ t₂ : ℝ → ℝ} (u : ℝ) (hβ : Measurable β) (hm₁ : Measurable t₁)
    (hm₂ : Measurable t₂) (h₁ : ∀ s, (2 : ℕ) • (t₁ s : Circle) = 0)
    (h₂ : ∀ s, (2 : ℕ) • (t₂ s : Circle) = 0) (n k : ℕ)
    (o : ∀ J : Layer ι k, ↥J.valᶜ) :
    I u (fun s => layer N i s (β s) u (t₁ s) (t₂ s) n k) =
      ∑ J : Layer ι k, mass univ (probability N) J.val *
        I u (fun s => rowsMean N J.val (o J) s (β s) u (t₁ s) (t₂ s) n) := by
  simp_rw [fun s => layer_rows N hN i s (β s) u (t₁ s) (t₂ s) (h₁ s) (h₂ s) n k o]
  exact weighted_integral u (fun J : Layer ι k => mass univ (probability N) J.val)
    (fun J s => rowsMean N J.val (o J) s (β s) u (t₁ s) (t₂ s) n)
    (fun J => SignFiberGateOverlap.rowsMean_measurable N J.val (o J) hβ hm₁ hm₂ u n)
    (fun J s => rows_bound N J.val (o J) s (β s) u (t₁ s) (t₂ s) n)

/-- Fixed parameters, with the finite input average exposed for use with
single-pattern bounds. All rows use the same q in the threshold test. -/
theorem layer_integral (N : ι → ℕ) (hN : ∀ i, 0 < N i)
    (i : ι) (β u t₁ t₂ : ℝ)
    (h₁ : (2 : ℕ) • (t₁ : Circle) = 0) (h₂ : (2 : ℕ) • (t₂ : Circle) = 0)
    (n k : ℕ) (hk : k < Fintype.card ι) :
    I u (fun s => layer N i s β u t₁ t₂ n k) =
      ∑ J : Layer ι k, mass univ (probability N) J.val *
        I u (fun s => (∑ q : ↥(event N J.val),
          if n ≤ ∑ σ ∈ pins (pin hk J), (diskHits N J.val σ q.val s β u t₁ t₂).card
          then (1 : ℝ) else 0) / (event N J.val).card) := by
  exact moving N hN i (β := fun _ => β) (t₁ := fun _ => t₁) (t₂ := fun _ => t₂)
    u measurable_const measurable_const measurable_const (fun _ => h₁) (fun _ => h₂)
    n k (pin hk)

end
end GrossCrossings.Directional.SignFiberGateLayer
