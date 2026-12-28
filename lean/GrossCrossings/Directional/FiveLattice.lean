import GrossCrossings.Directional.FiveUnique
import GrossCrossings.Directional.WindowIntegral
import Mathlib.Tactic.FinCases

/-!
# Five types from a genuine lattice

In the full-rank event below volume radius two, choose any three short
independent vectors. They form an integral basis. Their coordinates identify
*all* nonzero short vectors with the signed version of one of the 51 lists.
This uses the determinant bound proved here for arbitrary triples, including
dependent ones. No externally supplied coordinate bound is required.
-/

namespace GrossCrossings.Directional.Five

open Module WindowIntegral

noncomputable section

variable {L : Submodule ℤ (Space 3)}

def coord (B : Basis (Fin 3) ℤ L) (x : L) : Vec :=
  (B.repr x 0, B.repr x 1, B.repr x 2)

theorem coord_injective (B : Basis (Fin 3) ℤ L) : Function.Injective (coord B) := by
  intro x y he
  simp only [coord, Prod.mk.injEq] at he
  apply B.repr.injective
  ext i
  fin_cases i
  · exact he.1
  · exact he.2.1
  · exact he.2.2

theorem coord_neg (B : Basis (Fin 3) ℤ L) (x : L) :
    coord B (-x) = opp (coord B x) := by simp [coord, opp]

theorem coord_det (B : Basis (Fin 3) ℤ L) (x y z : L) :
    det (coord B x) (coord B y) (coord B z) = B.det ![x,y,z] := by
  simp [Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply, det, coord]
  ring

theorem short_det [DiscreteTopology L] [IsZLattice ℝ L] (B : Basis (Fin 3) ℤ L) (hvol : ZLattice.covolume L = 1)
    {b : ℝ} (hb : b ^ 3 < 2) (x y z : L)
    (hx : ‖(x : Space 3)‖ ≤ b) (hy : ‖(y : Space 3)‖ ≤ b)
    (hz : ‖(z : Space 3)‖ ≤ b) :
    (det (coord B x) (coord B y) (coord B z)).natAbs ≤ 1 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let u : Fin 3 → L := ![x,y,z]
  let w := fun i => (u i : Space 3)
  have hs (i : Fin 3) : ‖w i‖ ≤ b := by
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  have hp : ∏ i, ‖w i‖ < 2 := by
    calc
      ∏ i, ‖w i‖ ≤ ∏ _i : Fin 3, b :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hs i)
      _ = b ^ 3 := by simp
      _ < 2 := hb
  have heq : |e.toBasis.det w| = |(B.det u : ℝ)| := by
    rw [volume_eq e B w (fun i => (u i).property), hvol, one_mul]
  let _ : Fact (finrank ℝ (Space 3) = 3) :=
    ⟨finrank_euclideanSpace.trans (Fintype.card_fin 3)⟩
  have hlt : |B.det u| < 2 := by
    have h := e.toBasis.orientation.abs_volumeForm_apply_le w
    rw [e.toBasis.orientation.volumeForm_robust e rfl, heq] at h
    exact_mod_cast h.trans_lt hp
  rw [coord_det]
  change (B.det u).natAbs ≤ 1
  rw [abs_lt] at hlt
  omega

def shortPos (B : Basis (Fin 3) ℤ L) (b : ℝ) (v : Vec) : Prop :=
  Positive v ∧ ∃ x : L, ‖(x : Space 3)‖ ≤ b ∧ coord B x = v

theorem short_axes (B : Basis (Fin 3) ℤ L) {b : ℝ}
    (hs : ∀ i, ‖(B i : Space 3)‖ ≤ b) : ∀ v ∈ axes, shortPos B b v := by
  intro v hv
  simp only [axes, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨by decide +kernel, B 0, hs 0, by simp [coord, e₁]⟩
  · exact ⟨by decide +kernel, B 1, hs 1, by simp [coord, e₂]⟩
  · exact ⟨by decide +kernel, B 2, hs 2, by simp [coord, e₃]⟩

theorem short_bounded [DiscreteTopology L] [IsZLattice ℝ L] (B : Basis (Fin 3) ℤ L) (hvol : ZLattice.covolume L = 1)
    {b : ℝ} (hb : b ^ 3 < 2) : Bounded (shortPos B b) := by
  rintro _ ⟨_,x,hx,rfl⟩ _ ⟨_,y,hy,rfl⟩ _ ⟨_,z,hz,rfl⟩
  exact short_det B hvol hb x y z hx hy hz

theorem signed_iff (B : Basis (Fin 3) ℤ L) {b : ℝ} {s : List Vec}
    (he : ∀ v, v ∈ s ↔ shortPos B b v) (x : L) :
    coord B x ∈ signed s ↔ x ≠ 0 ∧ ‖(x : Space 3)‖ ≤ b := by
  have hpos {y : L} (hy : coord B y ∈ s) : y ≠ 0 ∧ ‖(y : Space 3)‖ ≤ b := by
    obtain ⟨hp,z,hz,hzy⟩ := (he _).mp hy
    have hzy' := coord_injective B hzy
    subst z
    refine ⟨?_,hz⟩
    rintro rfl
    simp [coord, Positive] at hp
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact hpos h
    · obtain ⟨v,hv,heq⟩ := List.mem_map.mp h
      have hn : coord B (-x) ∈ s := by
        rw [coord_neg, ← heq]
        simpa [opp] using hv
      simpa using hpos hn
  · rintro ⟨hn,hx⟩
    apply in_signed
    apply (he _).mpr
    have hz : coord B x ≠ (0,0,0) := by
      intro h
      exact hn (coord_injective B (by simpa [coord] using h : coord B x = coord B 0))
    have hp : Positive (coord B x) ∨ Positive (opp (coord B x)) := by
      revert hz
      generalize coord B x = v
      obtain ⟨a,b,c⟩ := v
      simp [Positive,opp]
      omega
    by_cases h : Positive (coord B x)
    · exact ⟨by simp [normalize, h],x,hx,by simp [normalize,h]⟩
    · rw [normalize, if_neg h]
      exact ⟨hp.resolve_left h,-x,by simpa using hx,coord_neg B x⟩

/-- The full-rank data alone supply a canonical list, its two-sided
coordinate interpretation, and the unique integral orbit of each of
its full-rank subsets. Apply `corrections` to the returned membership. -/
theorem lattice [DiscreteTopology L] [IsZLattice ℝ L] (hvol : ZLattice.covolume L = 1)
    {b : ℝ} (hb : b ^ 3 < 2) (w : Fin 3 → Space 3)
    (hw : ∀ i, w i ∈ L) (hi : LinearIndependent ℝ w) (hs : ∀ i, ‖w i‖ ≤ b) :
    ∃ B : Basis (Fin 3) ℤ L, (∀ i, (B i : Space 3) = w i) ∧
      ∃ s ∈ configs, (∀ v, v ∈ s ↔ shortPos B b v) ∧
        (∀ x : L, coord B x ∈ signed s ↔ x ≠ 0 ∧ ‖(x : Space 3)‖ ≤ b) ∧
        ∀ t ∈ fullSets s, ∀ k, Represents t k ↔ shape t = k := by
  obtain ⟨B,hB⟩ := short_basis hvol hw hi hs hb
  have hshort : ∀ i, ‖(B i : Space 3)‖ ≤ b := fun i => by rw [hB]; exact hs i
  obtain ⟨s,hc,he⟩ := represent (shortPos B b) (short_axes B hshort)
    (short_bounded B hvol hb) (fun _ h => h.1)
  exact ⟨B,hB,s,hc,he,signed_iff B he, fun _ ht => subset_type hc ht⟩

end

end GrossCrossings.Directional.Five
