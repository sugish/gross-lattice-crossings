import GrossCrossings.Directional.CriticalDensityMass
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Critical width: failure of weighted concentration

For a fixed width, the local hypotheses are block frequencies, large-prime
tails, bounds on the normalization and the equal-minor graph estimate.
The partner counts are arbitrary natural numbers.
-/

namespace GrossCrossings.Directional.CriticalDensity
open Finset Filter
noncomputable section

/-- The normalized input at one radius. For box counts take
m D = m_D/T, w D j = W_{D,j}/(TU²), G D = G_D/(TU²), scale = XT. -/
structure Grid where
  s : Finset ℕ
  m : ℕ → ℝ
  w : ℕ → ℕ → ℝ
  K : ℕ → ℕ → ℕ
  G : ℕ → ℝ
  scale : ℝ
  hs : ∀ D ∈ s, D ≠ 0
  hm : ∀ D ∈ s, 0 ≤ m D
  hw : ∀ D ∈ s, ∀ j ∈ range D, 0 ≤ w D j

def Grid.W (F : Grid) (D : ℕ) := ∑ j ∈ range D, F.w D j

def Grid.L (F : Grid) (ℓ : ℝ) (D : ℕ) :=
  ℓ * (F.scale / D) * partners F.s F.m D

def Grid.expectation (F : Grid) (ℓ : ℝ) :=
  ∑ D ∈ F.s, F.W D * F.L ℓ D

def Grid.deviation (F : Grid) (ℓ : ℝ) :=
  ∑ D ∈ F.s, ∑ j ∈ range D, F.w D j * |(F.K D j : ℝ) - F.L ℓ D|

def Grid.relative (F : Grid) (ℓ : ℝ) := F.deviation ℓ / F.expectation ℓ

theorem Grid.W_nonneg (F : Grid) {D : ℕ} (h : D ∈ F.s) : 0 ≤ F.W D :=
  sum_nonneg (F.hw D h)

/-- A finite estimate, independent of the origins of the counts. -/
theorem Grid.obstruction (F : Grid) (ℓ : ℝ) {S : Finset ℕ} {v b B M : ℝ}
    (hs : S ⊆ F.s) (hv : 0 < v) (hb : 0 < b) (hB : 0 < B) (hM : 0 < M)
    (hw : v ≤ ∑ D ∈ S, F.W D) (hu : (∑ D ∈ F.s, F.W D) ≤ B)
    (hL : ∀ D ∈ S, b ≤ F.L ℓ D ∧ F.L ℓ D ≤ 1/2)
    (hL' : ∀ D ∈ F.s, 0 ≤ F.L ℓ D ∧ F.L ℓ D ≤ M) :
    0 < F.expectation ℓ ∧ v*b / (B*M) ≤ F.relative ℓ := by
  have hsub : v*b ≤ ∑ D ∈ S, F.W D * F.L ℓ D := by
    refine (mul_le_mul_of_nonneg_right hw hb.le).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun D h => mul_le_mul_of_nonneg_left (hL D h).1 (F.W_nonneg (hs h))
  have hpos : 0 < F.expectation ℓ := (mul_pos hv hb).trans_le <| hsub.trans
    (sum_le_sum_of_subset_of_nonneg hs fun D h _ =>
      mul_nonneg (F.W_nonneg h) (hL' D h).1)
  have hupper : F.expectation ℓ ≤ B*M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hu hM.le)
    rw [sum_mul]
    exact sum_le_sum fun D h => mul_le_mul_of_nonneg_left (hL' D h).2 (F.W_nonneg h)
  have hdev : v*b ≤ F.deviation ℓ := by
    unfold deviation
    refine hsub.trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs ?_))
    · apply sum_le_sum
      intro D h
      rw [W, sum_mul]
      exact PartnerThreshold.weighted (range D) (F.K D) (fun _ => F.L ℓ D) (F.w D)
        (fun _ _ => (hL D h).2) (F.hw D (hs h))
    · exact fun D h _ => sum_nonneg fun j hj => mul_nonneg (F.hw D h j hj) (abs_nonneg _)
  refine ⟨hpos,(div_le_div_iff₀ (mul_pos hB hM) hpos).mpr ?_⟩
  exact mul_le_mul hdev hupper hpos.le ((mul_pos hv hb).le.trans hdev)

/-- Positive constants and fixed finite prime sets, chosen before taking limits.
A bounds total block mass, μ bounds source mass below, b bounds the mass
avoiding Z below. The pair g,G bounds the graph contribution per block. -/
structure Cutoffs where
  Y : Finset ℕ
  Z : Finset ℕ
  primes : ∀ p ∈ Z, Nat.Prime p
  lo : ℝ
  hi : ℝ
  A : ℝ
  μ : ℝ
  b : ℝ
  τ : ℝ
  C : ℝ
  g : ℝ
  G : ℝ
  lo_pos : 0 < lo
  hi_pos : 0 < hi
  A_pos : 0 < A
  μ_pos : 0 < μ
  b_pos : 0 < b
  τ_pos : 0 < τ
  τ_small : τ ≤ 1/2
  C_nonneg : 0 ≤ C
  loss : C * τ ≤ b/8
  g_pos : 0 < g
  G_pos : 0 < G

def Cutoffs.v (c : Cutoffs) := factor c.Z * c.g * c.μ / 8

theorem Cutoffs.v_pos (c : Cutoffs) : 0 < c.v :=
  div_pos (mul_pos (mul_pos (factor_pos c.primes) c.g_pos) c.μ_pos) (by norm_num)

/-- The actual inputs to the finite argument. No condition is imposed on
the integer counts or the individual weighted errors. -/
structure Bounds (c : Cutoffs) (F : Grid) (ℓ δ : ℝ) : Prop where
  norm : ∀ D ∈ F.s, c.lo ≤ F.scale / D ∧ F.scale / D ≤ c.hi
  total : (∑ D ∈ F.s, F.m D) ≤ c.A
  src : c.μ ≤ ∑ D ∈ sources F.s c.Y, F.m D
  upper : ℓ * c.hi * freeMass F.s c.Y F.m ≤ 1/2
  lower : c.b ≤ freeMass F.s c.Z F.m
  bad₁ : badMass F.s c.Z F.m ≤ c.μ / 2 * c.τ
  bad₂ : badMass F.s c.Z F.m ≤ c.b / 8
  δ_nonneg : 0 ≤ δ
  roots : ∀ D ∈ F.s, ∀ p ∈ D.primeFactors,
    divisibleMass F.s F.m p ≤ c.C * (1 / (p : ℝ)) + δ
  card : ∀ D ∈ F.s, (D.primeFactors.card : ℝ) * δ ≤ c.b/4
  graph : ∀ D ∈ F.s, c.g * F.m D ≤ F.G D ∧ F.G D ≤ c.G * F.m D
  err : (∑ D ∈ F.s, |F.W D - rho D * F.G D|) ≤ c.v

variable {ℓ δ : ℝ} {F : Grid} {c : Cutoffs}

/-- Every selected source has a nonvanishing mean below half an integer. -/
theorem means (hℓ : 0 < ℓ) (h : Bounds c F ℓ δ) {D : ℕ}
    (hd : D ∈ keep F.s c.Y c.Z c.τ) :
    ℓ * c.lo * (c.b/2) ≤ F.L ℓ D ∧ F.L ℓ D ≤ 1/2 := by
  have hD := keep_sub hd
  have hn := h.norm D hD
  have hl := retained_partners F.hs F.hm hd c.C_nonneg h.δ_nonneg h.lower h.bad₂
    c.loss (h.roots D hD) (h.card D hD)
  have hu := partners_upper F.hm (mem_filter.mp (mem_filter.mp hd).1).2
  constructor
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hn.1 hℓ.le) hl
      (half_pos c.b_pos).le (mul_nonneg hℓ.le (c.lo_pos.le.trans hn.1))
  · exact (mul_le_mul (mul_le_mul_of_nonneg_left hn.2 hℓ.le) hu
      (partners_nonneg F.hm D) (mul_nonneg hℓ.le c.hi_pos.le)).trans h.upper

def barrier (c : Cutoffs) (ℓ : ℝ) :=
  c.v * (ℓ * c.lo * (c.b/2)) / ((c.G * c.A + c.v) * (ℓ * c.hi * c.A))

theorem barrier_pos (c : Cutoffs) (hℓ : 0 < ℓ) : 0 < barrier c ℓ :=
  div_pos (mul_pos c.v_pos (mul_pos (mul_pos hℓ c.lo_pos) (half_pos c.b_pos)))
    (mul_pos (add_pos (mul_pos c.G_pos c.A_pos) c.v_pos)
      (mul_pos (mul_pos hℓ c.hi_pos) c.A_pos))

theorem finite (hℓ : 0 < ℓ) (h : Bounds c F ℓ δ) :
    0 < F.expectation ℓ ∧ barrier c ℓ ≤ F.relative ℓ := by
  have hsub := keep_energy F.hm c.primes c.g_pos c.τ_pos c.τ_small h.src h.bad₁
    (fun D hD => (h.graph D hD).1) h.err
  have htot := total_energy F.hm c.G_pos.le h.total (fun D hD => (h.graph D hD).2) h.err
  refine F.obstruction ℓ keep_sub c.v_pos
    (mul_pos (mul_pos hℓ c.lo_pos) (half_pos c.b_pos))
    (add_pos (mul_pos c.G_pos c.A_pos) c.v_pos) (mul_pos (mul_pos hℓ c.hi_pos) c.A_pos)
    hsub htot (fun _ hd => means hℓ h hd) ?_
  intro D hd
  have hn := h.norm D hd
  exact ⟨mul_nonneg (mul_nonneg hℓ.le (c.lo_pos.le.trans hn.1)) (partners_nonneg F.hm D),
    mul_le_mul (mul_le_mul_of_nonneg_left hn.2 hℓ.le)
      ((partners_total F.hm D).trans h.total) (partners_nonneg F.hm D)
      (mul_nonneg hℓ.le c.hi_pos.le)⟩

/-- The extended-real formulation needs no upper bound on the errors.
The width is arbitrary but fixed before the finite cutoffs are chosen. -/
theorem positive_liminf {α : Type*} {l : Filter α} [l.NeBot] (f : α → Grid)
    (hℓ : 0 < ℓ) (h : ∀ᶠ i in l, ∃ δ, Bounds c (f i) ℓ δ) :
    0 < liminf (fun i => ((f i).relative ℓ : EReal)) l := by
  have hp : (0 : EReal) < (barrier c ℓ : EReal) := by
    exact_mod_cast barrier_pos c hℓ
  apply hp.trans_le
  have ht : Tendsto (fun _ : α => (barrier c ℓ : EReal)) l (nhds (barrier c ℓ : EReal)) :=
    tendsto_const_nhds
  rw [← ht.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [h] with i hi
  obtain ⟨δ,hδ⟩ := hi
  exact EReal.coe_le_coe (finite hℓ hδ).2

end
end GrossCrossings.Directional.CriticalDensity
