import GrossCrossings.Directional.LawRowGap

/-!
# A common period for the two arithmetic tests

This period is deliberately redundant. Its purpose is to identify a
single union of residue classes without using any precomputed short-axis
table or any classification of local square classes.
-/

open Filter Topology
namespace GrossCrossings.Directional
namespace LongAxis

/-- Every short-axis norm and every potentially obstructing long-axis norm
divide this number. -/
noncomputable def rowPeriod (x : ℝ) : ℕ := (max 300 ⌈36*x⌉₊).factorial

theorem rowPeriod_pos (x : ℝ) : 0 < rowPeriod x := Nat.factorial_pos _

def RowAvoid (p : ℕ) (x : ℝ) : Prop := ¬ RowHit p x ∧ ¬ LongCondition p x

variable {p q : ℕ} {x : ℝ}

private theorem reduce_period {d : ℤ} (hd : 0 < d)
    (hb : d ≤ ((max 300 ⌈36*x⌉₊ : ℕ):ℤ)) (h : p ≡ q [MOD rowPeriod x]) :
    (p:ℤ) ≡ (q:ℤ) [ZMOD d] := by
  have hdiv : d.toNat ∣ rowPeriod x := Nat.dvd_factorial (by omega) (by omega)
  have he : p % d.toNat = q % d.toNat := h.of_dvd hdiv
  change (p:ℤ) % d = (q:ℤ) % d
  rw [←Int.toNat_of_nonneg hd.le]
  exact_mod_cast he

theorem RowHit.transfer (a : RowHit p x) (h : p ≡ q [MOD rowPeriod x]) : RowHit q x := by
  obtain ⟨d,A,B,m,hd,hd',ha,hb,hm,hc⟩ := a
  have he : (p:ℤ)%d = (q:ℤ)%d := reduce_period (d := d) (by omega) (by omega) h
  exact ⟨d,A,B,m,hd,hd',by rw [←he]; exact ha,by rw [←he]; exact hb,hm,hc⟩

theorem LongCondition.transfer (a : LongCondition p x) (hx : 20 < x)
    (h : p ≡ q [MOD rowPeriod x]) : LongCondition q x := by
  obtain ⟨d,w,b,u,v,hd,he,hw,hc,hp⟩ := a
  have hw' : (w:ℝ)^2 ≤ 36 := by
    exact_mod_cast (show w^2 ≤ 36 by nlinarith [hw.1,hw.2])
  have hle : (d:ℝ) ≤ (⌈36*x⌉₊:ℕ) :=
    le_trans hc.le ((mul_le_mul_of_nonneg_right hw' (by linarith : 0 ≤ x)).trans
      (Nat.le_ceil _))
  have hb : d ≤ (⌈36*x⌉₊:ℕ) := by exact_mod_cast hle
  have hmod := reduce_period (d := d) (by omega) (by omega) h
  have hw'' := ((hmod.add_right (6*u^2)).sub_right (w*u*v)).add_right (b*v^2)
  refine ⟨d,w,b,u,v,hd,he,hw,hc,?_⟩
  exact Int.dvd_of_emod_eq_zero (Eq.trans hw''.symm (Int.emod_eq_zero_of_dvd hp))

theorem rowAvoid_congr (hx : 20 < x) (h : p ≡ q [MOD rowPeriod x]) :
    RowAvoid p x ↔ RowAvoid q x :=
  ⟨fun a => ⟨fun b => a.1 (b.transfer h.symm),fun b => a.2 (b.transfer hx h.symm)⟩,
   fun a => ⟨fun b => a.1 (b.transfer h),fun b => a.2 (b.transfer hx h)⟩⟩

end LongAxis
namespace GrossBridge
open LongAxis

/-- A residue test at the level of the intrinsic statistic. -/
theorem gross_periodic {x : ℝ} (hx : 20 < x) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ p : ℕ in atTop, p.Prime →
      (primeRatio grossMaximum p ≤ 1/6+1/(6*x)+δ ↔ RowAvoid (p % rowPeriod x) x) := by
  filter_upwards [gross_row_gap hx] with δ hδ
  filter_upwards [hδ] with p h
  intro hp
  exact (h hp).trans (rowAvoid_congr hx (Nat.mod_modEq _ _).symm)

end GrossBridge
end GrossCrossings.Directional

#print axioms GrossCrossings.Directional.GrossBridge.gross_periodic
