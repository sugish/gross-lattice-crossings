import GrossCrossings.Directional.ThreeAllOrders
import GrossCrossings.Directional.ThreeExceptionalRate
import GrossCrossings.Directional.ThreeOrderRange
import GrossCrossings.Directional.ThreeSelectedLimit

/-! # From the two error scales to the selected law

We allow a subsequence of prefix lengths. The independent estimate is
an input, including its constant. The growth rates of its two terms
are derived here from the odd-prime product assumption.
-/

namespace GrossCrossings.Directional.ThreeTransition

noncomputable section

open Filter Topology Real ThreeExceptionalRate ThreePrefix ThreePivot
open ThreeOrderRange ThreeSelectedLimit

variable {ι : Type*} {l : Filter ι} {m r : ι → ℕ}
    {L x k : ℝ} {F H : ι → ℝ}

def scale (m r : ℕ) := falling m r * mass m

theorem order_range (hm : Tendsto m l atTop) (hL : 0 < L)
    (hc : Tendsto (fun i => critical (m i) (r i)) l (𝓝 L)) :
    ∀ᶠ i in l, 1 ≤ r i ∧ r i ≤ ThreeOrderRange.count (m i) := by
  have ht := factorial_ratio hm (order_small hm hL hc)
  filter_upwards [eventually_positive hm hL hc,
    ht.eventually (lt_mem_nhds zero_lt_one)] with i hr hi
  have hg : 0 < labels (m i) ^ r i := pow_pos (by unfold labels; positivity) _
  have hf : 0 < falling (m i) (r i) := (div_pos_iff_of_pos_right hg).mp hi
  refine ⟨hr, Nat.descFactorial_pos.mp ?_⟩
  unfold falling at hf
  unfold ThreeOrderRange.count
  exact_mod_cast hf

/-- The threshold also covers either side of the critical window. -/
theorem transition (hpnt : PrimeLog) (hm : Tendsto m l atTop)
    (hL : 0 < L) (hc : Tendsto (fun i => critical (m i) (r i)) l (𝓝 L))
    (hx : 0 < x) (hk : 0 < k)
    (hsel : Mixed l (fun i => (m i : ℝ)) (fun i => scale (m i) (r i)) F H)
    (href : Mixed l (fun i => (m i : ℝ)) (fun i => scale (m i) (r i)) H
      (fun i => x ^ r i + k * scale (m i) (r i))) :
    Mixed l (fun i => (m i : ℝ)) (fun i => scale (m i) (r i)) F
      (fun i => x ^ r i + k * scale (m i) (r i)) ∧
    Tendsto (fun i => F i / (x ^ r i + k * scale (m i) (r i))) l (𝓝 1) ∧
    (∀ᶠ i in l, 0 < F i) ∧
    Tendsto (fun i => log (F i) / m i) l (𝓝 (max 0 (log (L * exp 1 / 2)))) ∧
    (2 / exp 1 < L → Tendsto (fun i => F i / scale (m i) (r i)) l (𝓝 k)) := by
  have hmr : Tendsto (fun i => (m i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hm
  have hA : ∀ᶠ i in l, 0 < x ^ r i := Eventually.of_forall fun i => pow_pos hx _
  have hB : ∀ᶠ i in l, 0 < scale (m i) (r i) := by
    filter_upwards [order_range hm hL hc] with i hi
    exact mul_pos (ThreeScoreSquare.denominator_pos hi.2) (ThreeBudget.a_pos oddPrime_ge _)
  have ha : Tendsto (fun i => log (x ^ r i) / (m i : ℝ)) l (𝓝 0) := by
    have h := (order_small hm hL hc).mul_const (log x)
    rw [zero_mul] at h
    refine h.congr' (Eventually.of_forall fun i => ?_)
    change _ = log (x ^ r i) / (m i : ℝ)
    rw [log_pow]
    ring
  have hb : Tendsto (fun i => log (scale (m i) (r i)) / (m i : ℝ)) l
      (𝓝 (log (L * exp 1 / 2))) := by
    exact (falling_rate hpnt hm hL hc).congr' (Eventually.of_forall fun i => by unfold scale; ring)
  obtain ⟨hmix, ht, hp, hl⟩ := selected hmr hA hB ha hb hk hsel href
  exact ⟨hmix, ht, hp, hl, fun h => supercritical hmr hA hB ha hb h hk hsel href⟩

open Asymptotics ThreeSandwich ThreeRareOrders

variable {α : Type*} {l : Filter α} {m R K : α → ℕ}

/-- Transfer through the critical window for finite samples which can vary
with the index. Here x is the endpoint parameter in the low-order test
and u is the fixed parameter of the independent moment asymptotic.
The selection bounds and independent estimates are inputs. -/
theorem sample_limit
    {I J : α → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    {W : ∀ i, I i → ℝ} {Y : ∀ i, I i → ℕ}
    {V : ∀ i, J i → ℝ} {X Xj : ∀ i, J i → ℕ}
    {P S₀ S₁ S₂ : α → ℝ} {C x C₀ C₁ C₂ : ℝ}
    (hpnt : PrimeLog) (hm : Tendsto m l atTop)
    (hR : ∀ᶠ i in l, ThreePivot.pivot (m i) (R i))
    (hp : ∀ᶠ i in l, 0 < P i)
    (hpa : Tendsto (fun i => P i * mass (m i)) l atTop)
    (hmK : ∀ᶠ i in l, m i ≤ K i) (hK : ∀ᶠ i in l, 1 ≤ P i * mass (K i))
    (hw : ∀ᶠ i in l, ∀ j, 0 ≤ W i j) (hy : ∀ᶠ i in l, ∀ j, Y i j ≤ count (m i))
    (hv : ∀ᶠ i in l, ∀ j, 0 ≤ V i j) (hx : ∀ᶠ i in l, ∀ j, X i j ≤ count (m i))
    (hv₁ : ∀ᶠ i in l, ∑ j, V i j = 1) (hxj : ∀ᶠ i in l, ∀ j, Xj i j ≤ count (m i))
    (hC : 0 ≤ C) (hx₀ : 0 ≤ x)
    (hE : ∀ᶠ i in l, ThreeLowOrders.first (V i) (Xj i) (R i - 1) ≤ x ^ (R i - 1) + 1)
    (h6 : ∀ᶠ i in l, ∀ k, 1 ≤ k → k < R i →
      |moment (W i) (Y i) k - moment (V i) (X i) k| ≤
        C * (((K i - m i : ℕ) : ℝ) + 1) * k * √(ThreeLowOrders.second (V i) (Xj i) k / P i))
    (hwidth : (fun i => mean (count (m i)) (V i) (X i) (R i + 1) -
      perfectMass (count (m i)) (V i) (X i)) =o[l] (fun i => mass (m i)))
    (hpivot : Budget l P (fun i => mass (m i)) (fun i => ((K i - m i : ℕ) : ℝ) + 1)
      S₀ (fun i => mean (count (m i)) (W i) (Y i) (R i) -
        mean (count (m i)) (V i) (X i) (R i)) C₀)
    (hupper : Budget l P (fun i => mass (m i)) (fun i => ((K i - m i : ℕ) : ℝ) + 1)
      S₁ (fun i => mean (count (m i)) (W i) (Y i) (R i + 1) -
        mean (count (m i)) (V i) (X i) (R i + 1)) C₁)
    (hlower : Budget l P (fun i => mass (m i)) (fun i => ((K i - m i : ℕ) : ℝ) + 1)
      S₂ (fun i => perfectMass (count (m i)) (W i) (Y i) -
        perfectMass (count (m i)) (V i) (X i)) C₂)
    {r : α → ℕ} {L u k : ℝ}
    (hL : 0 < L) (hc : Tendsto (fun i => ThreePivot.critical (m i) (r i)) l (𝓝 L))
    (hu : 0 < u) (hk : 0 < k)
    (href : Mixed l (fun i => (m i : ℝ)) (fun i => scale (m i) (r i))
      (fun i => moment (V i) (X i) (r i)) (fun i => u ^ r i + k * scale (m i) (r i))) :
    let F := fun i => moment (W i) (Y i) (r i)
    Mixed l (fun i => (m i : ℝ)) (fun i => scale (m i) (r i)) F
      (fun i => u ^ r i + k * scale (m i) (r i)) ∧
    Tendsto (fun i => F i / (u ^ r i + k * scale (m i) (r i))) l (𝓝 1) ∧
    (∀ᶠ i in l, 0 < F i) ∧
    Tendsto (fun i => log (F i) / m i) l (𝓝 (max 0 (log (L * exp 1 / 2)))) ∧
    (2 / exp 1 < L → Tendsto (fun i => F i / scale (m i) (r i)) l (𝓝 k)) := by
  have hall := ThreeAllOrders.uniform hpnt hm hR hp hpa hmK hK hw hy hv hx hv₁ hxj
    hC hx₀ hE h6 hwidth hpivot hupper hlower
  exact transition hpnt hm hL hc hu hk (hall.mixed (order_range hm hL hc)) href

end

end GrossCrossings.Directional.ThreeTransition
