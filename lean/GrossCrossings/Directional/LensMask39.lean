import GrossCrossings.Directional.LensPoleClass38

/-! Relative control for perturbations of a pair of sphere sections. -/

noncomputable section

namespace GrossCrossings.Directional.LensMask39

open LensSphere31 LensPoleClass38

variable {n : ℕ}

/-- Leave a wedge pair unchanged. Use all of the displacement near
a putative simultaneous north pole. Only the original heights enter. -/
def weight (h k : ℝ) : ℝ := max 0 (min 1 (2 * min h k))

theorem bounds (h k : ℝ) : 0 ≤ weight h k ∧ weight h k ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem full {h k : ℝ} (hh : 1 / 2 ≤ h) (hk : 1 / 2 ≤ k) : weight h k = 1 := by
  unfold weight
  rw [min_eq_left (show 1 ≤ 2 * min h k by linarith [le_min hh hk]), max_eq_right zero_le_one]

theorem off {h k : ℝ} (hh : h = -1 ∨ k = -1) : weight h k = 0 := by
  have h₁ : min h k ≤ -1 := hh.elim (fun e => (min_le_left _ _).trans e.le)
    (fun e => (min_le_right _ _).trans e.le)
  exact max_eq_left ((min_le_right _ _).trans (show 2 * min h k ≤ 0 by linarith))

def move (u : E n × ℝ) (k : ℝ) (v : E n) : E n :=
  u.1 + weight u.2 k • (v - u.1)

theorem move_off {u : E n × ℝ} {k : ℝ} (h : u.2 = -1 ∨ k = -1) (v : E n) :
    move u k v = u.1 := by simp only [move, off h, zero_smul, add_zero]

theorem move_full {u : E n × ℝ} {k : ℝ} (h : 1 / 2 ≤ u.2) (h' : 1 / 2 ≤ k)
    (v : E n) : move u k v = v := by
  rw [move, full h h', one_smul, add_sub_cancel]

theorem move_close (u : E n × ℝ) (k : ℝ) (v : E n) :
    dist (move u k v) u.1 ≤ dist v u.1 := by
  rw [move, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (bounds _ _).1, dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (bounds _ _).2

theorem move_equiv (c : ℂ) (u : E n × ℝ) (k : ℝ) (v : E n) :
    move (c • u.1,u.2) k (c • v) = c • move u k v := by
  simp only [move, smul_add, smul_comm c (weight u.2 k), smul_sub]

theorem move_cont {X : Type*} [TopologicalSpace X] {u : X → E n × ℝ}
    {k : X → ℝ} {v : X → E n} (hu : Continuous u) (hk : Continuous k) (hv : Continuous v) :
    Continuous (fun x => move (u x) (k x) (v x)) :=
  hu.fst.add ((continuous_const.max (continuous_const.min
    (continuous_const.mul (hu.snd.min hk)))).smul (hv.sub hu.fst))

/-- A uniform common cap exists even for a family over an empty compact space. -/
theorem gap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {h : X → ℝ} (hc : Continuous h) (hn : ∀ x, h x < 1) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ x, h x ≤ a := by
  cases isEmpty_or_nonempty X with
  | inl hem => exact ⟨1 / 2, by norm_num, by norm_num, fun x => isEmptyElim x⟩
  | inr hne =>
    obtain ⟨x, _, hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
    obtain ⟨a, ha, ha'⟩ := exists_between (max_lt zero_lt_one (hn x))
    exact ⟨a, (le_max_left _ _).trans_lt ha, ha', fun y =>
      (hm (Set.mem_univ y)).trans ((le_max_right _ _).trans ha.le)⟩

theorem common {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {h k : X → ℝ} (hc : Continuous h) (kc : Continuous k)
    (hn : ∀ x, h x < 1 ∨ k x < 1) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ x, h x ≤ a ∨ k x ≤ a := by
  obtain ⟨a,ha,ha',hu⟩ := gap (hc.min kc) fun x => min_lt_iff.mpr (hn x)
  exact ⟨a,ha,ha',fun x => min_le_iff.mp (hu x)⟩

end GrossCrossings.Directional.LensMask39
