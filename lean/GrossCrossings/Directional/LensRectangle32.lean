import GrossCrossings.Directional.LensCells32
import GrossCrossings.Directional.LensFill32
import GrossCrossings.Directional.LensGrid32

/-!
# Small chains in the product of two lens-space covers

Use one family of contractible carriers in each sphere. In each factor the
transition to an even index admits the entire orbit, as required for the norm
operator in the boundary formula.
-/

noncomputable section

namespace GrossCrossings.Directional.LensRectangle32

open LensSphere31 LensChain32 LensGridBoundary32 LensGrid32

abbrev X (k : ℕ) := S (k + 1) × S (k + 1)

variable {p k : ℕ} [NeZero p]

def g (w : C p) (x : X k) : X k := (w • x.1, x.2)

def h (w : C p) (x : X k) : X k := (x.1, w • x.2)

private theorem rot_dist {n : ℕ} (w : C p) (x y : S n) :
    dist (w • x) (w • y) = dist x y :=
  (scalarIso (n := n) w).isometry.dist_eq (x : E n) (y : E n)

theorem g_isometry (w : C p) : Isometry (g (k := k) w) := by
  refine Isometry.of_dist_eq fun x y => ?_
  simp only [Prod.dist_eq, g, rot_dist]

theorem h_isometry (w : C p) : Isometry (h (k := k) w) := by
  refine Isometry.of_dist_eq fun x y => ?_
  simp only [Prod.dist_eq, h, rot_dist]

theorem g_iterate (w : C p) (r : ℕ) (x : X k) :
    ((g w)^[r]) x = ((w ^ r) • x.1, x.2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]
    rfl

theorem h_iterate (w : C p) (r : ℕ) (x : X k) :
    ((h w)^[r]) x = (x.1, (w ^ r) • x.2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]
    rfl

theorem g_period (w : C p) (x : X k) : ((g w)^[p]) x = x := by
  have hw : w ^ p = 1 := Subtype.ext ((mem_rootsOfUnity ..).mp w.property)
  rw [g_iterate, hw, one_smul]

theorem h_period (w : C p) (x : X k) : ((h w)^[p]) x = x := by
  have hw : w ^ p = 1 := Subtype.ext ((mem_rootsOfUnity ..).mp w.property)
  rw [h_iterate, hw, one_smul]

theorem commute (w : C p) : Function.Commute (g (k := k) w) (h w) :=
  fun _ => rfl

private theorem fills_product {U V : Set (S (k + 1))}
    (hu : IsCompact U ∧ ContractibleSpace ↥U) (hv : IsCompact V ∧ ContractibleSpace ↥V) :
    Fills p (U ×ˢ V) := by
  let _ : ContractibleSpace ↥U := hu.2
  let _ : ContractibleSpace ↥V := hv.2
  exact fun _ he => LensFill32.fill (hu.1.prod hv.1) (Homeomorph.Set.prod U V).contractibleSpace he

/-- The chains run through bidegree `(2*k+1, 2*k)` at any prescribed positive mesh. -/
theorem rectangle (ho : Odd p) (w : C p) {ε : ℝ} (he : 0 < ε) :
    ∃ (x0 : X k) (A : ℕ → ℕ → Ch p (X k)), A 0 0 = pt x0 ∧
      (∀ i j, i ≤ 2 * k + 1 → j ≤ 2 * k → Held Set.univ ε (i + j + 1) (A i j)) ∧
      ∀ i j, i ≤ 2 * k + 1 → j ≤ 2 * k → 0 < i + j →
        bd (A i j) = B (g w) (h w) A i j := by
  obtain ⟨D, ⟨x, hx⟩, hs, hd⟩ := LensCells32.cells (k := k) ho w
  let F (i j : ℕ) : Set (X k) := D i ×ˢ D j
  have step (i : ℕ) (hi : i ≤ 2 * k + 1) (hp : 0 < i) (z : S (k + 1))
      (hz : z ∈ D (i - 1)) :
      z ∈ D i ∧ w • z ∈ D i ∧ (i % 2 = 0 → ∀ a : C p, a • z ∈ D i) := by
    have hstep := hs (i - 1) (by omega) z hz
    rw [Nat.sub_add_cancel hp] at hstep
    exact ⟨hstep.1, hstep.2.1, fun _ => hstep.2.2 (Nat.odd_iff.mpr (by omega))⟩
  have row : ∀ i j, i ≤ 2 * k + 1 → j ≤ 2 * k → 0 < i →
      Step (g w) i (F (i - 1) j) (F i j) := by
    intro i j hi _ hp
    refine ⟨fun z hz => ⟨(step i hi hp _ hz.1).1, hz.2⟩,
      fun z hz => ⟨(step i hi hp _ hz.1).2.1, hz.2⟩, ?_⟩
    intro heven r z hz
    rw [g_iterate]
    exact ⟨(step i hi hp _ hz.1).2.2 heven (w ^ r), hz.2⟩
  have col : ∀ i j, i ≤ 2 * k + 1 → j ≤ 2 * k → 0 < j →
      Step (h w) j (F i (j - 1)) (F i j) := by
    intro i j _ hj hp
    have sj := step j (by omega) hp
    refine ⟨fun z hz => ⟨hz.1, (sj _ hz.2).1⟩,
      fun z hz => ⟨hz.1, (sj _ hz.2).2.1⟩, ?_⟩
    intro heven r z hz
    rw [h_iterate]
    exact ⟨hz.1, (sj _ hz.2).2.2 heven (w ^ r)⟩
  have hf : ∀ i j, i ≤ 2 * k + 1 → j ≤ 2 * k → 0 < i + j → Fills p (F i j) :=
    fun i j hi hj _ => fills_product (hd i hi) (hd j (by omega))
  have hbase : (x, x) ∈ F 0 0 := ⟨hx, hx⟩
  obtain ⟨A, ha, hsmall, hb⟩ := build_rectangle (g_isometry w) (h_isometry w)
    (g_period w) (h_period w) (commute w) hbase row col hf he
  exact ⟨(x, x), A, ha, fun i j hi hj =>
    (hsmall i j hi hj).mono (Set.subset_univ _) le_rfl, hb⟩

#print axioms rectangle

end GrossCrossings.Directional.LensRectangle32
