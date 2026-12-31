import GrossCrossings.Directional.LensTargetBalls43

/-!
# Separated copies on the entire source

Apply the target deformations before restricting to any skeleton. At each
time a branch depends only on the value of the input map. At the endpoint
the branches have disjoint supports, so their fold about the south pole
is sphere-valued even for an empty label type.
-/

namespace GrossCrossings.Directional.LensCopies43

open LensSphere31 LensNormalize39 LensTargetBalls43

/-- A finite fold with at most one non-basepoint entry lies on the sphere. -/
theorem fold_unit {G : Type*} [Fintype G] {n : ℕ} (v : G → E n × ℝ)
    (hu : ∀ i, normSq (v i) = 1)
    (hs : ∀ i j, i ≠ j → v i = (0,-1) ∨ v j = (0,-1)) :
    normSq ((0,-1) + ∑ i, (v i - (0,-1))) = 1 := by
  classical
  by_cases h : ∀ i, v i = (0,-1)
  · simp [h, normSq]
  obtain ⟨i, hi⟩ := not_forall.mp h
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (fun j _ hj => sub_eq_zero.mpr ((hs j i hj).resolve_right hi)),
    add_comm, sub_add_cancel, hu]

/-- Every labelled copy starts at f, is fixed on the south-pole fiber and
is constant on every other fiber of f at each time. The separated copies
at time one fold to a continuous map to the same sphere. -/
theorem exists_copies (G : Type*) [Fintype G] {X : Type*} [TopologicalSpace X] {n : ℕ}
    (hn : 0 < n) (f : X → E n × ℝ) (hf : Continuous f) (hu : ∀ x, normSq (f x) = 1) :
    ∃ T : G → X × unitInterval → E n × ℝ,
      (∀ i, Continuous (T i)) ∧
      (∀ i z, normSq (T i z) = 1) ∧
      (∀ i x, T i (x,0) = f x) ∧
      (∀ i x, f x = (0,-1) → ∀ t, T i (x,t) = (0,-1)) ∧
      (∀ i x y, f x = f y → ∀ t, T i (y,t) = T i (x,t)) ∧
      (∀ i j, i ≠ j → ∀ x, T i (x,1) = (0,-1) ∨ T j (x,1) = (0,-1)) ∧
      Continuous (fun x => (0,-1) + ∑ i, (T i (x,1) - (0,-1))) ∧
      ∀ x, normSq ((0,-1) + ∑ i, (T i (x,1) - (0,-1))) = 1 := by
  obtain ⟨H,hc,hs,h0,he,ha⟩ := exists_balls G hn
  let F (x : X) : Sphere n := ⟨f x, hu x⟩
  have hF : Continuous F := hf.subtype_mk _
  let T (i : G) (z : X × unitInterval) := H i (F z.1, z.2)
  have hT (i : G) : Continuous (T i) :=
    (hc i).comp ((hF.comp continuous_fst).prodMk continuous_snd)
  refine ⟨T, hT, fun i z => hs i _, fun i x => h0 i (F x),
    fun i x hx t => he i (F x) t hx, ?_, fun i j hij x => ha (F x) i j hij, ?_, ?_⟩
  · intro i x y hxy t
    have h : F x = F y := Subtype.ext hxy
    exact congrArg (fun z => H i (z,t)) h.symm
  · exact continuous_const.add (continuous_finsetSum _ fun i _ =>
      ((hT i).comp (continuous_id.prodMk continuous_const)).sub continuous_const)
  · intro x
    exact fold_unit (fun i => T i (x,1)) (fun i => hs i _) (ha (F x))

#print axioms fold_unit
#print axioms exists_copies

end GrossCrossings.Directional.LensCopies43
