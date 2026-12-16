import GrossCrossings.Directional.SlopeConnection

/-!
# Lower bounds from primitive counts

The adjugate of `polar c k W b v u` has shortest axis in the last
coordinate in the application. Its marked plane is x = 0. When the
plane on the right is saturated, choose an integral basis adapted to it.
The right block need not be reduced. The two plane restrictions agree
as soon as the axis length and signed inner product agree, with the
same index k and determinant 2p. The existence of this basis and the
transfer of the plane are geometric inputs.
-/
namespace GrossCrossings.Directional

variable {p H d k b W x y z T c v u : ℤ}

/-- A reduced block costs at least b off the marked plane. -/
theorem projected_off_plane (hk : 0 < k) (hb : k ≤ b) (hw : W^2 ≤ k^2)
    (hx : x ≠ 0) (y : ℤ) : b ≤ b*x^2-W*x*y+k*y^2 := by
  have hw₁ : 0 ≤ k-W := by nlinarith
  have hw₂ : 0 ≤ k+W := by nlinarith
  have hx₁ : 1 ≤ x^2 := by have := sq_pos_of_ne_zero hx; omega
  have h₁ : 1 ≤ x^2-x*y+y^2 := by
    have : 1 ≤ 2*(x^2-x*y+y^2) := by
      linarith only [hx₁, sq_nonneg y, sq_nonneg (x-y)]
    omega
  have h₂ : 1 ≤ x^2+x*y+y^2 := by
    have : 1 ≤ 2*(x^2+x*y+y^2) := by
      linarith only [hx₁, sq_nonneg y, sq_nonneg (x+y)]
    omega
  linarith only [mul_le_mul_of_nonneg_left hx₁ (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left h₁ hw₂, mul_le_mul_of_nonneg_left h₂ hw₁]

/-- Any nonzero projection costs at least k. -/
theorem projected_off_axis (hk : 0 < k) (hb : k ≤ b) (hw : W^2 ≤ k^2)
    (hxy : x ≠ 0 ∨ y ≠ 0) : k ≤ b*x^2-W*x*y+k*y^2 := by
  by_cases hx : x = 0
  · subst x
    have hy : y ≠ 0 := hxy.resolve_left (not_not.mpr rfl)
    have hy₁ : 1 ≤ y^2 := by have := sq_pos_of_ne_zero hy; omega
    simpa using mul_le_mul_of_nonneg_left hy₁ hk.le
  exact hb.trans (projected_off_plane hk hb hw hx y)

theorem off_axis_lift (hp : 0 < p) (hk : 0 < k) (hb : k ≤ b) (hw : W^2 ≤ k^2)
    (hxy : x ≠ 0 ∨ y ≠ 0) (h : d*H = 4*p*(b*x^2-W*x*y+k*y^2)+T^2) :
    4*p*k ≤ d*H := by
  rw [h]
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (projected_off_axis hk hb hw hxy) (by omega)) (sq_nonneg T)

theorem off_plane_lift (hp : 0 < p) (hk : 0 < k) (hb : k ≤ b) (hw : W^2 ≤ k^2)
    (hx : x ≠ 0) (h : d*H = 4*p*(b*x^2-W*x*y+k*y^2)+T^2) :
    4*p*b ≤ d*H := by
  rw [h]
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (projected_off_plane hk hb hw hx y) (by omega)) (sq_nonneg T)

theorem polar_axis_completion (hd : d = 4*k*b-W^2) (hc : d*c = p+k*u^2-W*u*v+b*v^2)
    (x y z : ℤ) :
    d * Glue.value (polar c k W b v u).adjugate x y z =
      4*p*(b*x^2-W*x*y+k*y^2)+(d*z+(W*u-2*b*v)*x+(W*v-2*k*u)*y)^2 := by
  rw [← axis_completion hd hc]
  simp only [Glue.value, polar, Matrix.adjugate_fin_three, Matrix.cons_val, Matrix.of_apply, hd]
  ring

private theorem box_bound {s L : ℤ} (h : s^2 ≤ L) :
    -(L+1) ≤ s ∧ s ≤ L+1 := by
  have hn := sq_nonneg s
  constructor <;> nlinarith [sq_nonneg (s+1), sq_nonneg (s-1)]

/-- Finiteness is needed on the right because count uses Set.ncard.
The box is in the three completed-square coordinates. -/
theorem polar_axis_finite (hp : 0 < p) (hk : 0 < k) (hd : 0 < d)
    (hdet : d = 4*k*b-W^2) (hc : d*c = p+k*u^2-W*u*v+b*v^2) (H : ℤ) :
    {a : ℤ × ℤ × ℤ | sixPrimitive a ∧
      Glue.value (polar c k W b v u).adjugate a.1 a.2.1 a.2.2 = H}.Finite := by
  let f : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ :=
    fun ⟨x,y,z⟩ => (x,2*k*y-W*x,d*z+(W*u-2*b*v)*x+(W*v-2*k*u)*y)
  have hinj : Function.Injective f := by
    rintro ⟨x,y,z⟩ ⟨X,Y,Z⟩ he
    simp only [f, Prod.mk.injEq] at he
    obtain ⟨rfl,hy,hz⟩ := he
    have ey := mul_left_cancel₀ (show 2*k ≠ 0 by omega) (by linarith only [hy] : 2*k*y = 2*k*Y)
    subst Y
    have ez := mul_left_cancel₀ hd.ne' (by linarith only [hz] : d*z = d*Z)
    rw [ez]
  let I := Finset.Icc (-(4*k*d*H+1)) (4*k*d*H+1)
  apply Set.Finite.of_finite_image (f := f) _ hinj.injOn
  apply (I.product (I.product I)).finite_toSet.subset
  rintro _ ⟨⟨x,y,z⟩,⟨_,hv⟩,rfl⟩
  change Glue.value (polar c k W b v u).adjugate x y z = H at hv
  let A := 2*k*y-W*x
  let B := d*z+(W*u-2*b*v)*x+(W*v-2*k*u)*y
  have he : 4*k*d*H = 4*p*d*x^2 + 4*p*A^2 + 4*k*B^2 := by
    rw [← hv, mul_assoc (4*k) d, polar_axis_completion hdet hc]
    unfold A B
    rw [hdet]
    ring
  have hpd : 1 ≤ 4*p*d := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_right hpd (sq_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_right (show 1 ≤ 4*p by omega) (sq_nonneg A)
  have h₃ := mul_le_mul_of_nonneg_right (show 1 ≤ 4*k by omega) (sq_nonneg B)
  change (x,A,B) ∈ I ×ˢ (I ×ˢ I)
  simp only [I, Finset.mem_product, Finset.mem_Icc]
  refine ⟨box_bound ?_, box_bound ?_, box_bound ?_⟩ <;>
    linarith only [he, h₁, h₂, h₃, sq_nonneg x, sq_nonneg A, sq_nonneg B]

variable {N : Mat}

/-- Above the axis norm a primitive representative cannot be axial. -/
theorem off_axis_count (hp : 0 < p) (hk : 0 < k) (hb : k ≤ b) (hw : W^2 ≤ k^2)
    (hd : 0 < d) (hdet : d = 4*k*b-W^2) (hc : d*c = p+k*u^2-W*u*v+b*v^2)
    (he : count N H < count (polar c k W b v u) H) (hH : d < H) :
    4*p*k ≤ d*H := by
  have hpos := lt_of_le_of_lt (Nat.zero_le _) he
  unfold count at hpos
  obtain ⟨⟨x,y,z⟩,hprim,hn⟩ := (Set.ncard_pos (polar_axis_finite hp hk hd hdet hc H)).mp hpos
  change Glue.value (polar c k W b v u).adjugate x y z = H at hn
  have hs := polar_axis_completion hdet hc x y z
  rw [hn] at hs
  apply off_axis_lift hp hk hb hw _ hs
  by_cases hx : x = 0
  · subst x
    right
    rintro rfl
    simp [sixPrimitive] at hprim
    rcases (show z = 1 ∨ z = -1 by omega) with rfl | rfl <;>
      have : H = d := mul_left_cancel₀ hd.ne' (by linarith only [hs] : d*H = d*d) <;>
      omega
  exact Or.inl hx

/-- Geometric input at H. In a basis extending the transferred plane,
the right polar matrix has the same first entry 2k, determinant 2p,
axis norm d and signed plane pairing t. Only its count at H is needed. -/
def SharedPlaneAt (p d k t : ℤ) (N : Mat) (H : ℤ) : Prop :=
  ∃ B R V U C : ℤ, d = 4*k*B-R^2 ∧ d*C = p+k*U^2-R*U*V+B*V^2 ∧
    R*V-2*k*U = t ∧ count (polar C k R B V U) H = count N H

/-- The coordinate plane is saturated on both sides. The identity map
on its triples preserves primitivity and norm, so a strict excess gives
a primitive left witness outside the plane. -/
theorem off_plane_witness (hp : 0 < p) (hk : 0 < k) (hd : 0 < d)
    (hdet : d = 4*k*b-W^2) (hc : d*c = p+k*u^2-W*u*v+b*v^2)
    (he : count N H < count (polar c k W b v u) H)
    (hs : SharedPlaneAt p d k (W*v-2*k*u) N H) :
    ∃ x y z : ℤ, x ≠ 0 ∧ sixPrimitive (x,y,z) ∧
      Glue.value (polar c k W b v u).adjugate x y z = H := by
  obtain ⟨B,R,V,U,C,hD,hC,ht,hcount⟩ := hs
  rw [← hcount] at he
  by_contra hbad
  apply (not_le.mpr he)
  apply Set.ncard_le_ncard _ (polar_axis_finite hp hk hd hD hC H)
  rintro ⟨x,y,z⟩ ⟨hprim,hn⟩
  have hx : x = 0 := by
    by_contra hx
    exact hbad ⟨x,y,z,hx,hprim,hn⟩
  subst x
  refine ⟨hprim, ?_⟩
  change Glue.value (polar C k R B V U).adjugate 0 y z = H
  change Glue.value (polar c k W b v u).adjugate 0 y z = H at hn
  apply mul_left_cancel₀ hd.ne'
  rw [← hn, polar_axis_completion hD hC, polar_axis_completion hdet hc, ht]
  simp

theorem off_plane_count (hp : 0 < p) (hk : 0 < k) (hb : k ≤ b) (hw : W^2 ≤ k^2)
    (hd : 0 < d) (hdet : d = 4*k*b-W^2) (hc : d*c = p+k*u^2-W*u*v+b*v^2)
    (he : count N H < count (polar c k W b v u) H)
    (hs : SharedPlaneAt p d k (W*v-2*k*u) N H) : 4*p*b ≤ d*H := by
  obtain ⟨x,y,z,hx,_,hn⟩ := off_plane_witness hp hk hd hdet hc he hs
  have h := polar_axis_completion hdet hc x y z
  rw [hn] at h
  exact off_plane_lift hp hk hb hw hx h

/-- The two numerical lower estimates in EntranceData are now conclusions.
The transferred plane needs to be supplied only in the indicated branch. -/
theorem EntranceData.of_counts {g l t a : ℤ}
    (hp : 0 < p) (hk : 0 < k) (hb : k ≤ b) (hw : W^2 ≤ k^2)
    (hd : 0 < d) (hdet : d = 4*k*b-W^2) (hc : d*c = p+k*u^2-W*u*v+b*v^2)
    (hg : d*g = 4*p*k+t^2) (hl : d*l = 4*p*b+a^2)
    (ht : 0 ≤ t) (ht' : 2*t ≤ d) (ha : 4*a^2 ≤ d^2) (hmin : d ≤ g)
    (hupper : AxisWitness H d k g l t)
    (he : count N H < count (polar c k W b v u) H)
    (hs : d+g < H → (k = 6 ∨ k = 7) → SharedPlaneAt p d k (W*v-2*k*u) N H) :
    EntranceData p H d k b W g l t a :=
  ⟨hk,hb,hw,hdet,hg,hl,ht,ht',ha,hmin,hupper,
    off_axis_count hp hk hb hw hd hdet hc he,
    fun h₁ h₂ => off_plane_count hp hk hb hw hd hdet hc he (hs h₁ h₂)⟩

end GrossCrossings.Directional
