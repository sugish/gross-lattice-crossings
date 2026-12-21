import GrossCrossings.Directional.LawRowPeriod

/-!
# Periodic prime tests at every level strictly above one sixth

For small x the preceding grid point can be zero or negative. Using the
larger of that point and x/2 keeps the cutoff positive without losing any
long-axis obstruction. On each short axis d a single rounding of t*d
separates all projected layers at once.
-/

open Filter Topology
namespace GrossCrossings.Directional
namespace LongAxis
namespace AllCuts

variable {x t δ : ℝ} {p : ℕ} {d m : ℤ}

private theorem slope (hx : 0 < x) :
    (d:ℝ) < (24*(m:ℝ)-d)*x ↔ (1/6+1/(6*x))*(d:ℝ) < 4*(m:ℝ) := by
  constructor
  · intro h
    field_simp
    linarith only [h]
  · intro h
    field_simp at h
    linarith only [h]

/-- The same margin works simultaneously on every short axis. -/
private theorem rounding (t : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ d ∈ Finset.Icc (3:ℤ) 299,
      (t+δ)*(d:ℝ) < (⌊t*d⌋:ℝ)+1 := by
  apply (eventually_all_finset _).mpr
  intro d hd
  have hd' : 0 < (d:ℝ) := by
    exact_mod_cast (show 0 < d by have := (Finset.mem_Icc.mp hd).1; omega)
  have hpos := div_pos (sub_pos.mpr (Int.lt_floor_add_one (t*d))) hd'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hpos)] with δ hδ
  linarith only [(lt_div_iff₀ hd').mp hδ]

private theorem short_iff (hx : 0 < x) (hδ : 0 < δ) (hp : p.Prime)
    (hlarge : 10000000 ≤ p) (hbound : 3240000 ≤ (p:ℝ)*δ)
    (hr : ∀ d ∈ Finset.Icc (3:ℤ) 299,
      (1/6+1/(6*x)+δ)*(d:ℝ) < (⌊(1/6+1/(6*x))*d⌋:ℝ)+1) :
    ShortHit p x δ ↔ RowHit p x := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  constructor
  · rintro ⟨d,M,N,H,hd,hd',hM,hN,hs,hH,hb,he⟩
    obtain ⟨A,ha,rfl⟩ := (models_iff_labels hd hd').mp hM
    obtain ⟨B,hb',rfl⟩ := (models_iff_labels hd hd').mp hN
    have hpos : 0 < H := by
      by_contra! hz
      rw [show H = 0 by omega,Nat.cast_zero,zero_div] at hH
      exact hH.not_ge (by positivity)
    obtain ⟨i,hi,_⟩ := row_of_excess hp (by omega) hd hd' ha hb'
      (n := H) (by omega) (by omega) he
    obtain ⟨j,hj⟩ := hi.first
    refine ⟨d,A,B,j,hd,hd',ha,hb',hj,(slope hx).mpr ?_⟩
    have hest : (d:ℝ)*H ≤ 4*(p:ℝ)*j+3240000 := by
      exact_mod_cast (hj.estimate hp hlarge hd hd' ha hb' hpos hs hb he).2
    have hdR : (3:ℝ) ≤ d := by exact_mod_cast hd
    have hd0 : 0 < (d:ℝ) := by linarith
    apply lt_of_mul_lt_mul_right _ hp'.le
    linarith only [mul_lt_mul_of_pos_right ((lt_div_iff₀ hp').mp hH) hd0,
      hest,mul_le_mul_of_nonneg_left hbound hd0.le,hdR]
  · rintro ⟨d,A,B,m,hd,hd',ha,hb,hm,hc⟩
    obtain ⟨H,hH,hs,hbe,he⟩ := hm.exists_first hp hlarge hd hd' ha hb
    refine ⟨d,complete p d A,complete p d B,H,hd,hd',
      (models_iff_labels hd hd').mpr ⟨A,ha,rfl⟩,
      (models_iff_labels hd hd').mpr ⟨B,hb,rfl⟩,hs,?_,hbe,he⟩
    have hest : 4*(p:ℝ)*m ≤ (d:ℝ)*H := by
      exact_mod_cast (hm.estimate hp hlarge hd hd' ha hb hH hs hbe he).1
    have hfloor : ⌊(1/6+1/(6*x))*d⌋+1 ≤ 4*m := by
      apply Int.add_one_le_of_lt
      apply Int.floor_lt.mpr
      push_cast
      exact (slope hx).mp hc
    have hr' := hr d (Finset.mem_Icc.mpr (by omega))
    have hm' : (1/6+1/(6*x)+δ)*(d:ℝ) < 4*m :=
      lt_of_lt_of_le hr' (by exact_mod_cast hfloor)
    have hdR : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    apply (lt_div_iff₀ hp').mpr
    apply lt_of_mul_lt_mul_left _ hdR.le
    linarith only [hest,mul_lt_mul_of_pos_right hm' hp']

private theorem bounded_axis {w : ℤ} (hx : 0 < x) (hw : 1 ≤ w ∧ w ≤ 6)
    (hc : (d:ℝ) < (w:ℝ)^2*x) : (d:ℝ) ≤ 36*x := by
  have hw' : (w:ℝ)^2 ≤ 36 := by
    exact_mod_cast (show w^2 ≤ 36 by nlinarith [hw.1,hw.2])
  exact hc.le.trans (mul_le_mul_of_nonneg_right hw' hx.le)

private theorem lower (hx : 0 < x) (hy : 0 < max (x/2) (previous x))
    (hp : p.Prime) (hlarge : 138240 ≤ p) (hs : (36*x)^2 ≤ (p:ℝ))
    (a : LongCondition p x) :
    1/6+1/(6*max (x/2) (previous x)) < primeRatio matrixMaximum p := by
  obtain ⟨d,w,b,u,v,hd,he,hw,hc,hdiv⟩ := a
  have hdR : 0 ≤ (d:ℝ) := by exact_mod_cast (show 0 ≤ d by omega)
  have hdp : d^2 ≤ (p:ℤ) := by
    exact_mod_cast (pow_le_pow_left₀ hdR (bounded_axis hx hw hc) 2).trans hs
  exact matrix_ratio_gt hp hlarge hd he hw hdp hdiv hy
    ((previous_cut hw hc).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)))

private theorem transfer {q : ℕ} (hx : 0 < x)
    (h : p ≡ q [MOD rowPeriod x]) (a : LongCondition p x) : LongCondition q x := by
  obtain ⟨d,w,b,u,v,hd,he,hw,hc,hp⟩ := a
  have hb : d ≤ (⌈36*x⌉₊:ℕ) := by
    exact_mod_cast (bounded_axis hx hw hc).trans (Nat.le_ceil _)
  have hdiv : d.toNat ∣ rowPeriod x := Nat.dvd_factorial (by omega) (by omega)
  have hmod : (p:ℤ) ≡ (q:ℤ) [ZMOD d] := by
    have h' : p%d.toNat = q%d.toNat := h.of_dvd hdiv
    change (p:ℤ)%d = (q:ℤ)%d
    rw [←Int.toNat_of_nonneg (show 0 ≤ d by omega)]
    exact_mod_cast h'
  have hw' := ((hmod.add_right (6*u^2)).sub_right (w*u*v)).add_right (b*v^2)
  exact ⟨d,w,b,u,v,hd,he,hw,hc,
    Int.dvd_of_emod_eq_zero (Eq.trans hw'.symm (Int.emod_eq_zero_of_dvd hp))⟩

theorem matrix_periodic (hx : 0 < x) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ p : ℕ in atTop, p.Prime →
      (primeRatio matrixMaximum p ≤ 1/6+1/(6*x)+δ ↔ RowAvoid (p % rowPeriod x) x) := by
  let y := max (x/2) (previous x)
  have hy : 0 < y := lt_of_lt_of_le (by linarith : 0 < x/2) (le_max_left _ _)
  have hyx : y < x := by
    apply max_lt (by linarith)
    unfold previous
    linarith only [Int.ceil_lt_add_one (3600*x)]
  have hgap := sub_pos.mpr (one_div_lt_one_div_of_lt
    (by positivity : 0 < 6*y) (by linarith : 6*y < 6*x))
  filter_upwards [self_mem_nhdsWithin,rounding (1/6+1/(6*x)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hgap)] with δ (hδ : 0 < δ) hr hη
  obtain ⟨N,hN⟩ := exists_nat_gt (max (3240000/δ) ((36*x)^2))
  filter_upwards [matrix_upper hx hδ,eventually_ge_atTop 10000000,
    eventually_ge_atTop N] with p h hlarge hN'
  intro hp
  obtain ⟨hδp,hs⟩ := max_lt_iff.mp
    (lt_of_lt_of_le hN (show (N:ℝ) ≤ p by exact_mod_cast hN'))
  have hrow := short_iff hx hδ hp hlarge ((div_lt_iff₀ hδ).mp hδp).le hr
  have hmod := Nat.mod_modEq p (rowPeriod x)
  constructor
  · intro hle
    constructor
    · intro ha
      exact ((hrow.mpr (ha.transfer hmod)).exceeds hp (by omega)).not_ge hle
    · intro ha
      have hlo := lower hx hy hp (by omega) hs.le (transfer hx hmod ha)
      change δ < 1/(6*y)-1/(6*x) at hη
      change 1/6+1/(6*y) < _ at hlo
      linarith only [hle,hlo,hη]
  · intro ha
    by_contra! he
    rcases h hp he with hb | hb
    · exact ha.1 ((hrow.mp (hb.hit hp (by omega) hx hδ he)).transfer hmod.symm)
    · exact ha.2 (transfer hx hmod.symm hb)

end AllCuts
end LongAxis

namespace GrossBridge
open LongAxis

/-- Every real cutoff above the baseline admits a fixed finite residue
test, valid for all sufficiently small positive margins and, after fixing
such a margin, all sufficiently large primes. -/
theorem gross_all_cuts (t : ℝ) (ht : 1/6 < t) :
    ∃ m : ℕ, 0 < m ∧ ∃ P : ℕ → Prop,
      ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ p : ℕ in atTop, p.Prime →
        (primeRatio grossMaximum p ≤ t+δ ↔ P (p%m)) := by
  let x := 1/(6*t-1)
  have hx' : 0 < 6*t-1 := by linarith
  have hx : 0 < x := by unfold x; positivity
  have he : 1/6+1/(6*x) = t := by
    unfold x
    field_simp
    ring
  refine ⟨rowPeriod x,rowPeriod_pos x,fun r => RowAvoid r x,?_⟩
  filter_upwards [AllCuts.matrix_periodic hx] with δ hδ
  filter_upwards [hδ] with p h
  intro hp
  have h' := h hp
  rw [he] at h'
  rw [primeRatio,gross_eq_matrix hp.pos]
  exact h'

end GrossBridge
end GrossCrossings.Directional

#print axioms GrossCrossings.Directional.LongAxis.AllCuts.matrix_periodic
#print axioms GrossCrossings.Directional.GrossBridge.gross_all_cuts
