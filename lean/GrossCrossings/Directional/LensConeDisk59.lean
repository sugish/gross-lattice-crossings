import GrossCrossings.Directional.LensConeModel59

/-! # Radial tensor coordinates on both disk quotients

The index function may repeat any coordinate. A phase at radius zero
is irrelevant, and at positive radius it occurs exactly p times.
-/

noncomputable section

namespace GrossCrossings.Directional.LensCone59

open LensSphere31

variable {p n : ℕ}

def radialCoord (σ : Fin p → Fin n) (r : unitInterval) (x : S n) : ℂ :=
  (r.val : ℂ) * ∏ i : Fin p, x.val (σ i)

theorem continuous_radialCoord (σ : Fin p → Fin n)
    {X : Type*} [TopologicalSpace X] {r : X → unitInterval} {x : X → S n}
    (hr : Continuous r) (hx : Continuous x) :
    Continuous (fun t => radialCoord σ (r t) (x t)) := by
  unfold radialCoord
  exact (Complex.continuous_ofReal.comp hr.subtype_val).mul
    (continuous_finsetProd _ fun i _ =>
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) (σ i)).comp hx.subtype_val)

theorem radialCoord_move (σ : Fin p → Fin n) {r r' : unitInterval} {x x' : S n}
    {a : ℂ} (hr : r = r') (ha : r = 0 ∨ ∃ c : C p, a = (c.val : ℂ))
    (hx : x'.val = a • x.val) :
    radialCoord σ r x = radialCoord σ r' x' := by
  rw [← hr, radialCoord, radialCoord]
  rcases ha with hz | ⟨c, rfl⟩
  · rw [hz, show (0 : unitInterval).val = (0 : ℝ) from rfl, Complex.ofReal_zero,
      zero_mul, zero_mul]
  · have hu : c.val ^ p = 1 := c.property
    have hc : (c.val : ℂ) ^ p = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg (fun u : ℂˣ => (u : ℂ)) hu
    rw [hx]
    simp only [PiLp.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, hc, one_mul]

variable [NeZero p]

theorem disk_invariant (σ : Fin p → Fin n) {z z' : Dom n} (h : baseRel p z z') :
    radialCoord σ z.1 z.2.2.1 = radialCoord σ z'.1 z'.2.2.1 ∧
    radialCoord σ z.2.1 z.2.2.2 = radialCoord σ z'.2.1 z'.2.2.2 := by
  obtain ⟨a, b, hr, hs, _, _, ha, hb, hx, hy⟩ := h
  exact ⟨radialCoord_move σ hr ha hx, radialCoord_move σ hs hb hy⟩

def diskLeft (σ : Fin p → Fin n) : Disk p n → ℂ :=
  Quot.lift (fun z : Dom n => radialCoord σ z.1 z.2.2.1)
    (fun _ _ h => (disk_invariant σ h).1)

def diskRight (σ : Fin p → Fin n) : Disk p n → ℂ :=
  Quot.lift (fun z : Dom n => radialCoord σ z.2.1 z.2.2.2)
    (fun _ _ h => (disk_invariant σ h).2)

@[simp] theorem diskLeft_mk (σ : Fin p → Fin n) (z : Dom n) :
    diskLeft σ (Quot.mk (baseRel p) z) = radialCoord σ z.1 z.2.2.1 := rfl

@[simp] theorem diskRight_mk (σ : Fin p → Fin n) (z : Dom n) :
    diskRight σ (Quot.mk (baseRel p) z) = radialCoord σ z.2.1 z.2.2.2 := rfl

theorem continuous_diskLeft (σ : Fin p → Fin n) : Continuous (diskLeft σ) := by
  unfold diskLeft
  apply continuous_quot_lift
  exact continuous_radialCoord σ continuous_fst continuous_snd.snd.fst

theorem continuous_diskRight (σ : Fin p → Fin n) : Continuous (diskRight σ) := by
  unfold diskRight
  apply continuous_quot_lift
  exact continuous_radialCoord σ continuous_snd.fst continuous_snd.snd.snd

#print axioms disk_invariant
#print axioms continuous_diskLeft
#print axioms continuous_diskRight

end GrossCrossings.Directional.LensCone59
