import GrossCrossings.Directional.CriticalDensityLimit
import GrossCrossings.Directional.CriticalDensityPrimes

/-!
# Nonconcentration for every fixed positive width

The comparison constants, graph estimate, root estimate and box counting
hypotheses are independent of the width. The two finite prime cutoffs and
the resulting positive obstruction are selected inside the proof.
-/

namespace GrossCrossings.Directional.CriticalDensity
open Finset Filter
noncomputable section

variable {α : Type*} {l : Filter α} {f : α → Grid} {a A : ℝ}

/-- The arithmetic and geometric inputs used in the argument.
Use a common positive lower constant a and upper constant A.
All block, source and error masses are normalized as in Grid. -/
structure Estimates (f : α → Grid) (l : Filter α) (a A : ℝ) : Prop where
  a_pos : 0 < a
  A_pos : 0 < A
  basic : ∀ᶠ i in l,
    (∀ D ∈ (f i).s, a ≤ (f i).scale / D ∧ (f i).scale / D ≤ A) ∧
    (∑ D ∈ (f i).s, (f i).m D) ≤ A ∧
    (∀ D ∈ (f i).s, a * (f i).m D ≤ (f i).G D ∧ (f i).G D ≤ A * (f i).m D)
  graph : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
    (∑ D ∈ (f i).s, |(f i).W D - rho D * (f i).G D|) ≤ ε
  roots : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∃ δ : ℝ, 0 ≤ δ ∧
    (∀ D ∈ (f i).s, ∀ p ∈ D.primeFactors,
      divisibleMass (f i).s (f i).m p ≤ A * (1 / (p : ℝ)) + δ) ∧
    (∀ D ∈ (f i).s, (D.primeFactors.card : ℝ) * δ ≤ ε)
  box : ∃ N : ℕ, ∀ n ≥ N, ∃ μ : ℝ, 0 < μ ∧ ∀ᶠ i in l,
    μ ≤ (∑ D ∈ sources (f i).s (small n), (f i).m D) ∧
    a * factor (small n) ≤ freeMass (f i).s (small n) (f i).m ∧
    freeMass (f i).s (small n) (f i).m ≤ A * factor (small n) ∧
    badMass (f i).s (small n) (f i).m ≤ A / (2*(n : ℝ)+1)

/-- The order of choices is width, first cutoff, source density,
tail threshold coefficient, second cutoff, then radius. -/
theorem select_cutoffs (h : Estimates f l a A) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ∃ c : Cutoffs, ∀ᶠ i in l, ∃ δ, Bounds c (f i) ℓ δ := by
  obtain ⟨N,hbox⟩ := h.box
  obtain ⟨y,hy,hfirst⟩ := choose_first N (ℓ*A*A)
  obtain ⟨μ,hμ,hybox⟩ := hbox y hy
  have ha := h.a_pos
  have hA := h.A_pos
  let r := min (1/2 : ℝ) (a/8/A)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr₁ : r ≤ 1/2 := min_le_left _ _
  have hr₂ : A*r ≤ a/8 := by
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp (min_le_right _ _)
  let e := min (μ/2*r) (a/8)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  obtain ⟨z,hz,hsecond⟩ := choose_second y A he
  obtain ⟨_,_,hzbox⟩ := hbox z (hy.trans hz)
  have hπ := small_pos z
  have ht : r * factor (small z) ≤ 1/2 :=
    (mul_le_of_le_one_right hr.le (factor_le_one (prime_small z))).trans hr₁
  have hloss : A * (r * factor (small z)) ≤ a * factor (small z)/8 := by
    linarith only [mul_le_mul_of_nonneg_right hr₂ hπ.le]
  let c : Cutoffs := {
    Y := small y, Z := small z, primes := prime_small z,
    lo := a, hi := A, A := A, μ := μ, b := a * factor (small z),
    τ := r * factor (small z), C := A, g := a, G := A,
    lo_pos := ha, hi_pos := hA, A_pos := hA, μ_pos := hμ, b_pos := mul_pos ha hπ,
    τ_pos := mul_pos hr hπ, τ_small := ht, C_nonneg := hA.le,
    loss := hloss, g_pos := ha, G_pos := hA }
  refine ⟨c,?_⟩
  filter_upwards [h.basic,hybox,hzbox,h.graph c.v c.v_pos,
    h.roots (c.b/4) (div_pos c.b_pos (by norm_num))] with i hbase hyi hzi herr hroot
  obtain ⟨hn,hm,hg⟩ := hbase
  obtain ⟨hs,_,hu,_⟩ := hyi
  obtain ⟨_,hb,_,hbad⟩ := hzi
  obtain ⟨δ,hd,hp,hc⟩ := hroot
  refine ⟨δ,hn,hm,hs,?_,hb,?_,?_,hd,hp,hc,hg,herr⟩
  · change ℓ * A * freeMass (f i).s (small y) (f i).m ≤ 1/2
    rw [mul_assoc (ℓ*A) A] at hfirst
    exact (mul_le_mul_of_nonneg_left hu (mul_pos hℓ hA).le).trans hfirst
  · change badMass (f i).s (small z) (f i).m ≤ μ/2 * (r * factor (small z))
    rw [← mul_assoc]
    exact (hbad.trans hsecond).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hπ.le)
  · change badMass (f i).s (small z) (f i).m ≤ a * factor (small z)/8
    refine (hbad.trans hsecond).trans ?_
    have he₂ : e ≤ a/8 := min_le_right _ _
    linarith only [mul_le_mul_of_nonneg_right he₂ hπ.le]

/-- For every fixed positive width, both the lower bound and the
threshold radius can depend on the width. -/
theorem all_widths (h : Estimates f l a A) :
    ∀ ℓ : ℝ, 0 < ℓ → ∃ t : ℝ, 0 < t ∧
      ∀ᶠ i in l, 0 < (f i).expectation ℓ ∧ t ≤ (f i).relative ℓ := by
  intro ℓ hℓ
  obtain ⟨c,hc⟩ := select_cutoffs h ℓ hℓ
  refine ⟨barrier c ℓ,barrier_pos c hℓ,?_⟩
  filter_upwards [hc] with i hi
  obtain ⟨δ,hδ⟩ := hi
  exact finite hℓ hδ

/-- No limiting distribution or pointwise upper bound for the number
of partners is assumed. -/
theorem all_widths_liminf [l.NeBot] (h : Estimates f l a A) :
    ∀ ℓ : ℝ, 0 < ℓ → 0 < liminf (fun i => ((f i).relative ℓ : EReal)) l := by
  intro ℓ hℓ
  obtain ⟨_,hc⟩ := select_cutoffs h ℓ hℓ
  exact positive_liminf f hℓ hc

/-- Allow the actual partner counts to change with both endpoints.
All estimates apply to the original data and involve no counts. -/
theorem intervals [l.NeBot] (h : Estimates f l a A)
    (K : ℝ → ℝ → α → ℕ → ℕ → ℕ) (x y : ℝ) (hxy : x < y) :
    0 < liminf (fun i =>
      (({ f i with K := K x y i } : Grid).relative (y-x) : EReal)) l := by
  let f' := fun i => ({ f i with K := K x y i } : Grid)
  have h' : Estimates f' l a A :=
    ⟨h.a_pos,h.A_pos,h.basic,h.graph,h.roots,h.box⟩
  exact all_widths_liminf h' (y-x) (sub_pos.mpr hxy)

end
end GrossCrossings.Directional.CriticalDensity
