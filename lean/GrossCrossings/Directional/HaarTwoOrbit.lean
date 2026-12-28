import GrossCrossings.Directional.HaarTwoCompletion
import GrossCrossings.Directional.HaarTwoPrimitive
import GrossCrossings.Directional.HaarFiber

/-!
# Counting saturated ordered pairs by oriented frames

A saturated pair in a unimodular lattice has a completion of determinant one.
All such completions differ by integral combinations of the pair. The half-open
unit square in the two fibre coordinates therefore selects exactly one of them.
This gives the counting identity without a boundedness assumption on the set.
-/

namespace GrossCrossings.Directional.HaarTwoOrbit

open HaarUnfold WindowBasis ThreeFrameRealization MeasureTheory Set HaarFiber
open scoped ENNReal

noncomputable section

variable {g : G 3} {x y z w : Vec}

private theorem int_shift_zero {a : ℝ} {m : ℤ} (ha : a ∈ Ico (0 : ℝ) 1)
    (hm : a + (m : ℝ) ∈ Ico (0 : ℝ) 1) : m = 0 := by
  have h₀ : ⌊a⌋ = 0 := Int.floor_eq_iff.mpr (by simpa using ha)
  have h₁ : ⌊a + (m : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by simpa using hm)
  rwa [Int.floor_add_intCast, h₀, zero_add] at h₁

private theorem box_unique (hp : (x,y) ∈ primitive (lattice g))
    (hz : z ∈ lattice g) (hd : height x y z = 1) (hb : ![x,y,z] ∈ box)
    (hw : w ∈ lattice g) (he : height x y w = 1) (hc : ![x,y,w] ∈ box) : w = z := by
  obtain ⟨_,_,hi,hs⟩ := hp
  have hzero : height x y (w - z) = 0 := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ z, height_add, height_smul, hd, he]
    norm_num
  have hm : w - z ∈ ThreeSaturation.plane (lattice g) x y :=
    ⟨(lattice g).sub_mem hw hz, in_plane hi hzero⟩
  change ThreeSaturation.plane (lattice g) x y = _ at hs
  rw [hs] at hm
  obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp hm
  have hw' : w = z + (a : ℝ) • x + (b : ℝ) • y := by
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, add_assoc, hab]
    abel
  rw [mem_box, u_add (A := ![x,y,z]) (B := ![x,y,w]) hd rfl rfl a b hw',
    v_add (A := ![x,y,z]) (B := ![x,y,w]) hd rfl rfl a b hw'] at hc
  rw [mem_box] at hb
  rw [hw', int_shift_zero hb.1 hc.1, int_shift_zero hb.2 hc.2]
  simp

/-- Exactly one oriented third column has both coordinates in [0,1). -/
theorem box_completion (hp : (x,y) ∈ primitive (lattice g)) :
    ∃! z, z ∈ lattice g ∧ height x y z = 1 ∧ ![x,y,z] ∈ box := by
  obtain ⟨z,hz,hd⟩ := two_completion hp
  let A := ![x,y,z]
  let a := -⌊u A⌋
  let b := -⌊v A⌋
  let w := z + (a : ℝ) • x + (b : ℝ) • y
  have hw : w ∈ lattice g := by
    unfold w
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    exact (lattice g).add_mem ((lattice g).add_mem hz ((lattice g).smul_mem a hp.1))
      ((lattice g).smul_mem b hp.2.1)
  have he : height x y w = 1 := (height_shift x y z a b).trans hd
  have hc : ![x,y,w] ∈ box := by
    rw [mem_box, u_add (A := A) (B := ![x,y,w]) hd rfl rfl a b rfl, v_add (A := A) (B := ![x,y,w]) hd rfl rfl a b rfl]
    unfold a b
    rw [Int.cast_neg, Int.cast_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
  refine ⟨w, ⟨hw,he,hc⟩, ?_⟩
  rintro w' ⟨hw',he',hc'⟩
  exact box_unique hp hw he hc hw' he' hc'

private theorem vec_eta (A : HaarGroup.Frame 3) : ![A 0,A 1,A 2] = A := by
  funext i
  fin_cases i <;> rfl

private theorem orbit_primitive (g : G 3) (γ : (Γ 3).op) :
    (columns (γ • g) 0, columns (γ • g) 1) ∈ primitive (lattice g) := by
  rw [lattice_mul g ⟨γ.val.unop,γ.property⟩]
  exact columns_primitive (γ • g)

private theorem third_column (g : G 3) (γ : (Γ 3).op)
    (he : (columns (γ • g) 0, columns (γ • g) 1) = (x,y))
    (hb : columns (γ • g) ∈ box) :
    columns (γ • g) 2 ∈ lattice g ∧ height x y (columns (γ • g) 2) = 1 ∧
    ![x,y,columns (γ • g) 2] ∈ box := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  refine ⟨(orbit_iff g γ.val.unop).mpr γ.property 2, ?_⟩
  rw [height, vec_eta]
  exact ⟨det_columns _,hb⟩

/-- The two-column projection is bijective on the unit-square slice of the orbit. -/
def pairEquiv (g : G 3) (s : Set (E 3 × E 3)) :
    {γ : (Γ 3).op // γ • g ∈ columns ⁻¹' slice s} ≃
      ↥(primitive (lattice g) ∩ s) := by
  refine Equiv.ofBijective (fun γ => ⟨(columns (γ.val • g) 0,columns (γ.val • g) 1),
    orbit_primitive g γ.val,γ.property.2⟩) ?_
  constructor
  · intro γ δ he
    have he' : (columns (γ.val • g) 0,columns (γ.val • g) 1) =
        (columns (δ.val • g) 0,columns (δ.val • g) 1) := congrArg Subtype.val he
    have h₂ := (box_completion (orbit_primitive g δ.val)).unique
      (third_column g γ.val he' γ.property.1) (third_column g δ.val rfl δ.property.1)
    obtain ⟨h₀,h₁⟩ := Prod.mk.inj he'
    have hc : g * γ.val.val.unop = g * δ.val.val.unop := by
      apply columns_injective
      change columns (γ.val • g) = columns (δ.val • g)
      rw [← vec_eta (columns (γ.val • g)), h₀, h₁, h₂, vec_eta]
    exact Subtype.ext (Subtype.ext (MulOpposite.unop_injective (mul_left_cancel hc)))
  rintro ⟨⟨x,y⟩,hp,hs⟩
  obtain ⟨z,⟨hz,hd,hb⟩,_⟩ := box_completion hp
  let A := ![x,y,z]
  have hA (i : Fin 3) : A i ∈ lattice g := by
    fin_cases i
    · exact hp.1
    · exact hp.2.1
    · exact hz
  let h : G 3 := ⟨(axes 3).toBasis.toMatrix A,hd⟩
  have hh : columns h = A := by
    funext i
    ext j
    rfl
  have hg : g * (g⁻¹*h) = h := mul_inv_cancel_left _ _
  have hi : g⁻¹*h ∈ Γ 3 := (orbit_iff g _).mp (by rw [hg,hh]; exact hA)
  let γ : (Γ 3).op := ⟨MulOpposite.op (g⁻¹*h),hi⟩
  have he : columns (γ • g) = A := by
    change columns (g * (g⁻¹*h)) = _
    rw [hg,hh]
  have hm : γ • g ∈ columns ⁻¹' slice s := by
    rw [mem_preimage, he]
    exact ⟨hb,hs⟩
  refine ⟨⟨γ,hm⟩,Subtype.ext ?_⟩
  change (columns (γ • g) 0,columns (γ • g) 1) = (x,y)
  rw [he]
  rfl

/-- Counting is valid also for infinite slices. -/
theorem count_orbit (g : G 3) (s : Set (E 3 × E 3)) :
    Measure.count (primitive (lattice g) ∩ s) =
      ∑' γ : (Γ 3).op, (columns ⁻¹' slice s).indicator (1 : G 3 → ℝ≥0∞) (γ • g) := by
  let S := {γ : (Γ 3).op | γ • g ∈ columns ⁻¹' slice s}
  let T := primitive (lattice g) ∩ s
  let e : S ≃ T := pairEquiv g s
  have : Countable (Γ 3) := countable_group 3
  let eop : Γ 3 ≃ (Γ 3).op :=
    ⟨fun γ => ⟨MulOpposite.op γ.val,γ.property⟩, fun γ => ⟨γ.val.unop,γ.property⟩,
     fun _ => rfl, fun _ => rfl⟩
  have : Countable (Γ 3).op := Countable.of_equiv _ eop
  have : Countable T := Countable.of_equiv _ e
  have ht : T.Countable := Set.countable_coe_iff.mp this
  calc
    _ = (T.encard : ℝ≥0∞) := Measure.count_apply ht.measurableSet
    _ = (S.encard : ℝ≥0∞) := by rw [Set.encard_congr e]
    _ = ∑' _ : S, (1 : ℝ≥0∞) := by rw [ENNReal.tsum_one, ENat.card_coe_set_eq]
    _ = ∑' γ : (Γ 3).op, S.indicator 1 γ := tsum_subtype S (1 : (Γ 3).op → ℝ≥0∞)
    _ = _ := by
      apply tsum_congr
      intro γ
      simp [Set.indicator,S]

end

end GrossCrossings.Directional.HaarTwoOrbit
