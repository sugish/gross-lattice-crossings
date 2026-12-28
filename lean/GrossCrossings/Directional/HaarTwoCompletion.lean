import GrossCrossings.Directional.HaarOrbit
import GrossCrossings.Directional.ThreeFrameRealization
import GrossCrossings.Directional.HaarGroup

/-!
# Extending an ordered saturated pair to a positive lattice basis

The oriented heights over the plane are integral determinants. A smallest
positive height generates all of them by Euclidean division. Saturation
then says the resulting three columns generate the entire lattice.
-/

namespace GrossCrossings.Directional.HaarTwoOrbit

open HaarUnfold WindowBasis ThreeFrameRealization Module Set

noncomputable section

abbrev Vec := E 3

def height (x y z : Vec) := (axes 3).toBasis.det ![x,y,z]

variable {x y z : Vec} {g : G 3}

private theorem expanded (x y z : Vec) :
    height x y z =
      x 0 * y 1 * z 2 - x 0 * z 1 * y 2 - y 0 * x 1 * z 2 +
      y 0 * z 1 * x 2 + z 0 * x 1 * y 2 - z 0 * y 1 * x 2 := by
  change (HaarGroup.matrix ![x,y,z]).det = _
  rw [Matrix.det_fin_three]
  simp only [HaarGroup.matrix_apply, Matrix.cons_val]

theorem height_add (x y z z' : Vec) :
    height x y (z + z') = height x y z + height x y z' := by
  simp only [expanded, PiLp.add_apply]
  ring

theorem height_smul (x y z : Vec) (a : ℝ) :
    height x y (a • z) = a * height x y z := by
  simp only [expanded, PiLp.smul_apply, smul_eq_mul]
  ring

theorem height_shift (x y z : Vec) (a b : ℝ) :
    height x y (z + a • x + b • y) = height x y z := by
  rw [height_add, height_add, height_smul, height_smul]
  simp only [expanded]
  ring

private theorem off_plane (hi : LinearIndependent ℝ ![x,y])
    (ho : z ∉ Submodule.span ℝ ({x,y} : Set Vec)) : height x y z ≠ 0 := by
  rw [← Matrix.range_cons_cons_empty x y ![]] at ho
  have ht : LinearIndependent ℝ ![z,x,y] := hi.finCons ho
  have hn : height z x y ≠ 0 := ((axes 3).toBasis.is_basis_iff_det.mp
    ⟨ht, ht.span_eq_top_of_card_eq_finrank' finrank_euclideanSpace.symm⟩).ne_zero
  rw [show height x y z = height z x y by simp only [expanded]; ring]
  exact hn

theorem in_plane (hi : LinearIndependent ℝ ![x,y]) (hz : height x y z = 0) :
    z ∈ Submodule.span ℝ ({x,y} : Set Vec) := by
  by_contra ho
  exact off_plane hi ho hz

private theorem columns_mem (g : G 3) (i : Fin 3) : basis g i ∈ lattice g :=
  Submodule.subset_span (Set.mem_range_self _)

private theorem regular (g : G 3) (hi : LinearIndependent ℝ ![x,y]) :
    ∃ z ∈ lattice g, height x y z ≠ 0 := by
  by_contra! hh
  have hle : Submodule.span ℝ (range (basis g)) ≤ Submodule.span ℝ (range ![x,y]) := by
    rw [Matrix.range_cons_cons_empty, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact in_plane hi (hh _ (columns_mem g i))
  have hf := Submodule.finrank_mono hle
  rw [finrank_span_eq_card (basis g).linearIndependent, finrank_span_eq_card hi] at hf
  norm_num at hf

theorem height_int (hx : x ∈ lattice g) (hy : y ∈ lattice g) (hz : z ∈ lattice g) :
    ∃ n : ℤ, height x y z = n := by
  have h (i : Fin 3) : ![x,y,z] i ∈ lattice g := by
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  obtain ⟨n, hn⟩ := ThreePlaneUnique.det_multiple (axes 3) ![x,y,z] h
  rw [covolume, one_mul, abs_eq_abs] at hn
  rcases hn with hn | hn
  · exact ⟨n,hn⟩
  · exact ⟨-n,by rw [Int.cast_neg]; exact hn⟩

private theorem nat_height (hx : x ∈ lattice g) (hy : y ∈ lattice g)
    (hz : z ∈ lattice g) (hp : 0 < height x y z) :
    ∃ n : ℕ, 0 < n ∧ height x y z = n := by
  obtain ⟨n, hn⟩ := height_int hx hy hz
  rw [hn] at hp ⊢
  have hn' : 0 < n := by exact_mod_cast hp
  refine ⟨n.toNat, by omega, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hn'.le]

private theorem min_height (hp : (x,y) ∈ primitive (lattice g)) :
    ∃ z ∈ lattice g, 0 < height x y z ∧
      ∀ w ∈ lattice g, 0 < height x y w → height x y z ≤ height x y w := by
  classical
  obtain ⟨hx,hy,hi,_⟩ := hp
  have he : ∃ w ∈ lattice g, 0 < height x y w := by
    obtain ⟨w,hw,hw'⟩ := regular g hi
    rcases hw'.lt_or_gt with h | h
    · exact ⟨-w,(lattice g).neg_mem hw,by
        rw [← neg_one_smul ℝ w, height_smul, neg_one_mul]
        exact neg_pos.mpr h⟩
    exact ⟨w,hw,h⟩
  let P (n : ℕ) := 0 < n ∧ ∃ w ∈ lattice g, height x y w = n
  have hP : ∃ n, P n := by
    obtain ⟨w,hw,h⟩ := he
    obtain ⟨n,hn,hn'⟩ := nat_height hx hy hw h
    exact ⟨n,hn,w,hw,hn'⟩
  obtain ⟨hpos,z,hz,hz'⟩ := Nat.find_spec hP
  refine ⟨z,hz,by rw [hz']; exact_mod_cast hpos, ?_⟩
  intro w hw hw'
  obtain ⟨n,hn,hn'⟩ := nat_height hx hy hw hw'
  rw [hz',hn']
  exact_mod_cast (Nat.find_min' hP (m := n) ⟨hn,w,hw,hn'⟩)

theorem two_completion (hp : (x,y) ∈ primitive (lattice g)) :
    ∃ z ∈ lattice g, height x y z = 1 := by
  obtain ⟨z,hz,hpos,hle⟩ := min_height hp
  obtain ⟨hx,hy,hi,hs⟩ := hp
  let v : Fin 3 → Vec := ![x,y,z]
  have hv (i : Fin 3) : v i ∈ lattice g := by
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  have he : Submodule.span ℤ (range v) = lattice g := by
    refine le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr hv)) ?_
    intro w hw
    let m := ⌊height x y w / height x y z⌋
    let u := w - m • z
    have hu : u ∈ lattice g := (lattice g).sub_mem hw ((lattice g).smul_mem m hz)
    have hu' : height x y u = height x y w - (m:ℝ) * height x y z := by
      unfold u
      rw [← Int.cast_smul_eq_zsmul ℝ, sub_eq_add_neg, ← neg_smul, height_add,
        height_smul, neg_mul, sub_eq_add_neg]
    have h₁ := (le_div_iff₀ hpos).mp (Int.floor_le (height x y w / height x y z))
    have h₂ := (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one (height x y w / height x y z))
    have hzero : height x y u = 0 := by
      have h₃ : height x y u < height x y z := by rw [hu']; unfold m; linarith only [h₂]
      have h₄ : 0 ≤ height x y u := by rw [hu']; exact sub_nonneg.mpr h₁
      exact h₄.eq_or_lt.elim Eq.symm (fun h => (h₃.not_ge (hle u hu h)).elim)
    have hmem : u ∈ ThreeSaturation.plane (lattice g) x y := ⟨hu,in_plane hi hzero⟩
    change ThreeSaturation.plane (lattice g) x y = _ at hs
    rw [hs] at hmem
    obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp hmem
    let S := Submodule.span ℤ (range v)
    have hS (i : Fin 3) : v i ∈ S := Submodule.subset_span (mem_range_self i)
    rw [show w = a • x + b • y + m • z from by rw [hab]; exact (sub_add_cancel _ _).symm]
    exact S.add_mem (S.add_mem (S.smul_mem a (hS 0)) (S.smul_mem b (hS 1))) (S.smul_mem m (hS 2))
  have hli : LinearIndependent ℝ v := ((axes 3).toBasis.is_basis_iff_det.mpr
    (show IsUnit ((axes 3).toBasis.det v) from isUnit_iff_ne_zero.mpr hpos.ne')).1
  let B := (Basis.span (hli.restrict_scalars' (R := ℤ))).map (LinearEquiv.ofEq _ _ he)
  have hB : (fun i => (⟨v i,hv i⟩ : lattice g)) = ⇑B := by
    funext i
    unfold B
    rw [Basis.map_apply, Basis.span_apply]
    rfl
  have vol := WindowIntegral.volume_eq (axes 3) B v hv
  rw [covolume, hB, Basis.det_self, Int.cast_one, abs_one, one_mul] at vol
  exact ⟨z,hz,(abs_of_pos hpos).symm.trans vol⟩

end

end GrossCrossings.Directional.HaarTwoOrbit
