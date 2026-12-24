import GrossCrossings.Directional.ThreePlaneUnique

/-!
# Column replacement and short directions

We use actual unimodular lattices, including ties. The determinant test
is stated separately so it can also be applied to other convex sets.
-/

namespace GrossCrossings.Directional.WindowBasis

open Module MeasureTheory

noncomputable section

variable {n : ℕ}
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {L : Submodule ℤ (E n)} [DiscreteTopology L] [IsZLattice ℝ L]

private def integralBasis (L : Submodule ℤ (E n)) [DiscreteTopology L] [IsZLattice ℝ L] :
    Basis (Fin n) ℤ L :=
  (Free.chooseBasis ℤ L).reindex (Fintype.equivOfCardEq
    (by rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ, finrank_euclideanSpace]))

/-- A nonsingular short frame has volume at least one. -/
theorem unit_le (e : OrthonormalBasis (Fin n) ℝ (E n)) (hvol : ZLattice.covolume L = 1)
    (w : Fin n → E n) (hw : ∀ i, w i ∈ L) (hne : e.toBasis.det w ≠ 0) :
    1 ≤ |e.toBasis.det w| := by
  let B := integralBasis L
  let w' : Fin n → L := fun i => ⟨w i, hw i⟩
  have hint : (B.ofZLatticeBasis ℝ L).det w = (B.det w' : ℝ) := by
    rw [Basis.det_apply, Basis.det_apply, Int.cast_det]
    congr 1
    ext i j
    rw [Matrix.map_apply, Basis.toMatrix_apply, Basis.toMatrix_apply]
    exact B.ofZLatticeBasis_repr_apply ℝ L (w' j) i
  have hv : |e.toBasis.det (B.ofZLatticeBasis ℝ L)| = 1 := by
    have hb : ⇑(B.ofZLatticeBasis ℝ L) = Subtype.val ∘ ⇑B :=
      funext (B.ofZLatticeBasis_apply ℝ L)
    rw [hb, ← hvol, ZLattice.covolume_eq_det_mul_measureReal L volume B e.toBasis,
      measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume)]
    change _ = _ * (volume (parallelepiped e)).toReal
    rw [e.volume_parallelepiped, ENNReal.toReal_one, mul_one]
  have he : |e.toBasis.det w| = |(B.det w' : ℝ)| := by
    rw [e.toBasis.det.eq_smul_basis_det (B.ofZLatticeBasis ℝ L)]
    change |e.toBasis.det (B.ofZLatticeBasis ℝ L) * (B.ofZLatticeBasis ℝ L).det w| = _
    rw [abs_mul, hint, hv, one_mul]
  have hz : B.det w' ≠ 0 := by
    intro h
    simp [hne, h] at he
  rw [he]
  exact_mod_cast Int.one_le_abs hz

theorem coords_sq (e : OrthonormalBasis (Fin n) ℝ (E n)) (x : E n) :
    (∑ k, (e.toBasis.repr x k) ^ 2) = ‖x‖ ^ 2 := by
  simp_rw [e.coe_toBasis_repr_apply, e.repr_apply_apply]
  exact e.sum_sq_inner_right x

/-- If two distinct column replacements cannot both have volume at least one,
every short vector lies on one of the original lines. -/
theorem rigid_of_replacements [NeZero n] (hvol : ZLattice.covolume L = 1)
    (v : Fin n → E n) (hv : ∀ i, v i ∈ L) (hli : LinearIndependent ℝ v)
    (x : E n) (hx : x ∈ L) (e : OrthonormalBasis (Fin n) ℝ (E n))
    (test : ∀ i j : Fin n, i ≠ j →
      1 ≤ |((e.toBasis.toMatrix v).updateCol i (e.toBasis.repr x)).det| →
      1 ≤ |((e.toBasis.toMatrix v).updateCol j (e.toBasis.repr x)).det| → False) :
    ∃ i, ∃ c : ℝ, c • v i = x := by
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) :=
    (hli.span_eq_top_of_card_eq_finrank (by simp [E])).ge
  let B := Basis.mk hli hspan
  have hvB : ⇑B = v := Basis.coe_mk _ _
  have hd : e.toBasis.det v ≠ 0 := hvB ▸ (e.toBasis.isUnit_det B).ne_zero
  have hc (i : Fin n) (hi : B.repr x i ≠ 0) :
      1 ≤ |((e.toBasis.toMatrix v).updateCol i (e.toBasis.repr x)).det| := by
    rw [← Basis.toMatrix_update, ← Basis.det_apply]
    refine unit_le e hvol _ (fun k => ?_) ?_
    · by_cases hk : k = i
      · simpa [hk] using hx
      · simpa [hk] using hv k
    · have eq := LinearMap.congr_fun
        (e.toBasis.det_smul_mk_coord_eq_det_update hli hspan i) x
      change e.toBasis.det v * B.repr x i = e.toBasis.det (Function.update v i x) at eq
      rw [← eq]
      exact mul_ne_zero hd hi
  by_cases hz : x = 0
  · exact ⟨0, 0, by simp [hz]⟩
  obtain ⟨i, hi⟩ : ∃ i, B.repr x i ≠ 0 := by
    by_contra! h
    apply hz
    simpa [h] using (B.sum_repr x).symm
  refine ⟨i, B.repr x i, ?_⟩
  have he := B.sum_repr x
  rw [Finset.sum_eq_single i] at he
  · rw [← hvB]
    exact he
  · intro j _ hji
    have hzj : B.repr x j = 0 := by
      by_contra hj
      exact test j i hji (hc j hj) (hc i hi)
    rw [hzj, zero_smul]
  · simp

end

end GrossCrossings.Directional.WindowBasis
