import GrossCrossings.Directional.AxisBound
import GrossCrossings.Directional.AxisSix
import GrossCrossings.Directional.BinaryRigid
import GrossCrossings.Directional.CommonGlue

/-!
General six-axis completions. Unlike the normalized construction in
CommonGlue, the two gluing coordinates need not individually be units.
The common plane is x = 0. The boundary W = 6 admits two projected
directions for an off-plane minimum, up to simultaneous negation.
-/

open Matrix
namespace GrossCrossings.Directional.LongAxis

def base (b W u v c : ℤ) : Mat := !![12,W,v; W,2*b,u; v,u,2*c]

/-- q ↦ 5q and C ↦ C + 2qqᵀ in the original basis. -/
def mate (b W u v c : ℤ) : Mat :=
  base (b+W^2) (5*W) (u+2*W*v) (5*v) (c+v^2)

def norm (M : Mat) (x y z : ℤ) : ℤ := Glue.value M.adjugate x y z

variable {p d b W u v c x y z : ℤ}

theorem completions (hd : d = 24*b-W^2)
    (hp : d*c = p+6*u^2-W*u*v+b*v^2) :
    (base b W u v c).det = 2*p ∧ (mate b W u v c).det = 2*p ∧
    (24*c-v^2)*d-(W*v-12*u)^2 = 24*p := by
  rw [show p = d*c-6*u^2+W*u*v-b*v^2 by linarith only [hp], hd]
  simp only [mate, base, Matrix.det_fin_three, Matrix.cons_val, Matrix.of_apply]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem plane (hd : d = 24*b-W^2) (u v c y z : ℤ) :
    norm (base b W u v c) 0 y z = binaryNorm d (W*v-12*u) (24*c-v^2) z y ∧
    norm (mate b W u v c) 0 y z = binaryNorm d (W*v-12*u) (24*c-v^2) z y := by
  rw [hd]
  simp only [norm, Glue.value, mate, base, binaryNorm, Matrix.adjugate_fin_three,
    Matrix.cons_val, Matrix.of_apply]
  constructor <;> ring

private theorem avoids (hp : Prime p) (hbig : 3 < p) : ¬ 2 ∣ p ∧ ¬ 3 ∣ p := by
  constructor
  · rintro ⟨a,ha⟩
    rcases hp.dvd_or_dvd (show p ∣ 2*a by rw [← ha]) with h | h
    · have := Int.le_of_dvd (by decide : (0:ℤ) < 2) h
      omega
    · have := Int.le_of_dvd (show 0 < a by omega) h
      omega
  · rintro ⟨a,ha⟩
    rcases hp.dvd_or_dvd (show p ∣ 3*a by rw [← ha]) with h | h
    · have := Int.le_of_dvd (by decide : (0:ℤ) < 3) h
      omega
    · have := Int.le_of_dvd (show 0 < a by omega) h
      omega

/-- The new column is not ± the old one modulo 12, even for W = 6. -/
theorem column_obstruction (hpr : Prime p) (hbig : 3 < p) (hd : d = 24*b-W^2)
    (hp : d*c = p+6*u^2-W*u*v+b*v^2) :
    ¬ ((12 ∣ 5*W-W ∧ 12 ∣ 5*v-v) ∨ (12 ∣ 5*W+W ∧ 12 ∣ 5*v+v)) := by
  rw [hd] at hp
  obtain ⟨h₂,h₃⟩ := avoids hpr hbig
  rintro (⟨hw,hv⟩ | ⟨hw,hv⟩)
  · obtain ⟨i,rfl⟩ : 3 ∣ W := by omega
    obtain ⟨j,rfl⟩ : 3 ∣ v := by omega
    exact h₃ ⟨8*b*c-3*i^2*c-2*u^2+3*i*u*j-3*b*j^2, by linarith only [hp]⟩
  · obtain ⟨i,rfl⟩ : 2 ∣ W := by omega
    obtain ⟨j,rfl⟩ : 2 ∣ v := by omega
    exact h₂ ⟨12*b*c-2*i^2*c-3*u^2+2*i*u*j-2*b*j^2, by linarith only [hp]⟩

theorem expand (hd : d = 24*b-W^2) (hp : d*c = p+6*u^2-W*u*v+b*v^2)
    (x y z : ℤ) :
    d * norm (base b W u v c) x y z =
      4*p*sixForm b W x y + (d*z+(W*u-2*b*v)*x+(W*v-12*u)*y)^2 := by
  have he := axis_completion (k := 6) (W := W) (b := b) (d := d) (v := v)
    (by linarith only [hd]) hp x y z
  simp only [norm, Glue.value, base, Matrix.adjugate_fin_three,
    Matrix.cons_val, Matrix.of_apply, sixForm]
  rw [hd] at he ⊢
  linarith only [he]

private theorem unit_gap (hw : 1 ≤ W ∧ W ≤ 6) (y : ℤ) :
    y = 0 ∨ (W = 6 ∧ y = 1) ∨ 1 ≤ 6*y^2-W*y := by
  by_cases hn : y < 0
  · right; right
    linarith only [mul_le_mul_of_nonpos_right hw.1 hn.le, sq_nonneg y,
      (show y ≤ -1 by omega)]
  by_cases hy : 2 ≤ y
  · right; right
    have h : 1 ≤ 6*y-W := by omega
    linarith only [mul_le_mul hy h (by omega) (by omega)]
  rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl
  · exact Or.inl rfl
  · by_cases he : W = 6
    · exact Or.inr (Or.inl ⟨he,rfl⟩)
    · right; right
      linarith only [show W ≤ 5 by omega]

/-- Apart from a sign, the only bottom layer directions are (1,0)
and, precisely when W = 6, (1,1). -/
theorem layer_gap (hbig : 300 ≤ d) (hd : d = 24*b-W^2)
    (hw : 1 ≤ W ∧ W ≤ 6) (hx : x ≠ 0) (y : ℤ) :
    ((x = 1 ∨ x = -1) ∧ (y = 0 ∨ W = 6 ∧ y = x) ∧ sixForm b W x y = b)
      ∨ b+1 ≤ sixForm b W x y := by
  by_cases he : x = 1 ∨ x = -1
  · rcases he with rfl | rfl
    · rcases unit_gap hw y with rfl | ⟨rfl,rfl⟩ | h
      · simp [sixForm]
      · simp [sixForm]
      · right; unfold sixForm; linarith only [h]
    · rcases unit_gap hw (-y) with hy | ⟨hw',hy⟩ | h
      · simp [sixForm, show y = 0 by omega]
      · left
        refine ⟨Or.inr rfl, Or.inr ⟨hw', by omega⟩, ?_⟩
        rw [hw', show y = -1 by omega]
        unfold sixForm
        ring
      · right; unfold sixForm; linarith only [h]
  right
  have h₄ : 4 ≤ x^2 := by
    rcases (show x ≤ -2 ∨ 2 ≤ x by omega) with h | h <;> nlinarith
  have hW : W^2 ≤ 36 := by nlinarith [hw.1, hw.2]
  have hF : 24*sixForm b W x y = d*x^2+(12*y-W*x)^2 := by
    rw [hd]; unfold sixForm; ring
  linarith only [hF,hbig,hd,hW,sq_nonneg (12*y-W*x),
    mul_le_mul_of_nonneg_left h₄ (show 0 ≤ d by omega)]

/-- Any off-plane vector as short as a centered first lift is primitive
and lies in one of the permitted directions. -/
theorem short_direction (hbig : 300 ≤ d) (hd : d = 24*b-W^2)
    (hw : 1 ≤ W ∧ W ≤ 6) (hp : d*c = p+6*u^2-W*u*v+b*v^2)
    (hsize : d^2 < 16*p) (hx : x ≠ 0)
    (hn : 4*d*norm (base b W u v c) x y z ≤ 16*p*b+d^2) :
    (x = 1 ∨ x = -1) ∧ (y = 0 ∨ W = 6 ∧ y = x) ∧
      Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) = 1 := by
  rcases layer_gap hbig hd hw hx y with ⟨he,hy,_⟩ | hf
  · refine ⟨he,hy,?_⟩
    rcases he with rfl | rfl <;> simp
  have hp₀ : 0 < p := by linarith only [hsize, sq_nonneg d]
  exfalso
  linarith only [hn, expand hd hp x y z, mul_le_mul_of_nonneg_left hf hp₀.le,
    sq_nonneg (d*z+(W*u-2*b*v)*x+(W*v-12*u)*y), hsize]

theorem away (hbig : 300 ≤ d) (hd : d = 24*b-W^2) (hw : 1 ≤ W ∧ W ≤ 6)
    (hp : d*c = p+6*u^2-W*u*v+b*v^2) (hp₀ : 0 < p) (hx : x ≠ 0) (y z : ℤ) :
    p ≤ 6*norm (base b W u v c) x y z := by
  have hf : d ≤ 24*sixForm b W x y := by
    rcases layer_gap hbig hd hw hx y with ⟨_,_,he⟩ | he <;>
      linarith only [he, hd, sq_nonneg W]
  apply le_of_mul_le_mul_left _ (show 0 < d by omega)
  linarith only [expand hd hp x y z, mul_le_mul_of_nonneg_left hf hp₀.le,
    sq_nonneg (d*z+(W*u-2*b*v)*x+(W*v-12*u)*y)]

/-- The true minimum over all off-plane vectors is achieved by a
primitive vector (1,y,z), and its correction term is the least square
in the indicated one or two congruence classes. -/
theorem offplane_minimum (hbig : 300 ≤ d) (hd : d = 24*b-W^2)
    (hw : 1 ≤ W ∧ W ≤ 6) (hp : d*c = p+6*u^2-W*u*v+b*v^2)
    (hsize : d^2 < 16*p) :
    ∃ y z : ℤ, (y = 0 ∨ W = 6 ∧ y = 1) ∧
      Nat.gcd (1:ℤ).natAbs (Nat.gcd y.natAbs z.natAbs) = 1 ∧
      d*norm (base b W u v c) 1 y z =
        4*p*b+(d*z+(W*u-2*b*v)+(W*v-12*u)*y)^2 ∧
      (∀ i j : ℤ, i = 0 ∨ W = 6 ∧ i = 1 →
        (d*z+(W*u-2*b*v)+(W*v-12*u)*y)^2 ≤
          (d*j+(W*u-2*b*v)+(W*v-12*u)*i)^2) ∧
      ∀ x' y' z' : ℤ, x' ≠ 0 →
        norm (base b W u v c) 1 y z ≤ norm (base b W u v c) x' y' z' := by
  classical
  have hp₀ : 0 < p := by linarith only [hsize,sq_nonneg d]
  have hd₀ : 0 < d := by omega
  let Q := norm (base b W u v c)
  have layer (i j : ℤ) (hi : i = 0 ∨ W = 6 ∧ i = 1) :
      d*Q 1 i j = 4*p*b+(d*j+(W*u-2*b*v)+(W*v-12*u)*i)^2 := by
    have hf : sixForm b W 1 i = b := by
      rcases hi with rfl | ⟨rfl,rfl⟩ <;> simp [sixForm]
    unfold Q
    rw [expand hd hp, hf, mul_one]
  have pos (x y z : ℤ) (hx : x ≠ 0) : 0 ≤ Q x y z := by
    have h : p ≤ 6*Q x y z := away hbig hd hw hp hp₀ hx y z
    omega
  let P (n : ℕ) := ∃ x y z : ℤ, x ≠ 0 ∧ Q x y z = n
  have ex : ∃ n, P n :=
    ⟨(Q 1 0 0).toNat, 1,0,0,by decide,(Int.toNat_of_nonneg (pos 1 0 0 (by decide))).symm⟩
  obtain ⟨x,y,z,hx,he⟩ := Nat.find_spec ex
  have least (a i j : ℤ) (ha : a ≠ 0) : Q x y z ≤ Q a i j := by
    have hn := Int.toNat_of_nonneg (pos a i j ha)
    have hm : Nat.find ex ≤ (Q a i j).toNat := Nat.find_min' ex ⟨a,i,j,ha,hn.symm⟩
    omega
  obtain ⟨z₀,h₀,h₁⟩ := axis_center hd₀ (W*u-2*b*v)
  have hs : 4*d*Q x y z ≤ 16*p*b+d^2 := by
    linarith only [mul_le_mul_of_nonneg_left (least 1 0 z₀ (by decide)) hd₀.le,
      layer 0 z₀ (Or.inl rfl), mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h₁)]
  obtain ⟨hx',hy,_⟩ := short_direction hbig hd hw hp hsize hx hs
  have orient : ∃ i j : ℤ, (i = 0 ∨ W = 6 ∧ i = 1) ∧ Q 1 i j = Q x y z := by
    rcases hx' with rfl | rfl
    · exact ⟨y,z,hy,rfl⟩
    · refine ⟨-y,-z,by omega,?_⟩
      simp only [Q,norm,Glue.value]
      ring
  obtain ⟨i,j,hi,hij⟩ := orient
  refine ⟨i,j,hi,by simp,layer i j hi,?_,?_⟩
  · intro r s hr
    have h := least 1 r s (by decide)
    rw [← hij] at h
    linarith only [layer i j hi,layer r s hr,mul_le_mul_of_nonneg_left h hd₀.le]
  · intro r s t hr
    exact hij.le.trans (least r s t hr)

/-- No integral isometry of the two adjugates exists in a centered
plane basis. Neither gluing coordinate has to be a unit modulo 12. -/
theorem inequivalent_centered (hbig : 300 ≤ d) (hd : d = 24*b-W^2)
    (hw : 1 ≤ W ∧ W ≤ 6) (hp : d*c = p+6*u^2-W*u*v+b*v^2)
    (hpr : Prime p) (hsize : d^2 ≤ p) (ht : 2*|W*v-12*u| ≤ d) :
    ¬ ∃ A : Mat, (mate b W u v c).adjugate =
        Aᵀ * (base b W u v c).adjugate * A := by
  rintro ⟨A,he⟩
  have hb : 3 < p := by nlinarith only [hbig,hsize]
  obtain ⟨hM,hM',hH⟩ := completions hd hp
  have hg : d ≤ 24*c-v^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < d by omega)
    linarith only [hH,sq_nonneg (W*v-12*u),hsize,hb]
  obtain ⟨ht₀,ht',hg',hs⟩ := binary_strict hpr ht hg
    (show d*(24*c-v^2)-(W*v-12*u)^2 = 24*p by linarith only [hH]) (by omega)
  have col (j : Fin 3) :
      norm (base b W u v c) (A 0 j) (A 1 j) (A 2 j) = (mate b W u v c).adjugate j j := by
    rw [he]
    simp only [norm, Glue.value, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    ring
  have hy : norm (base b W u v c) (A 0 1) (A 1 1) (A 2 1) = 24*c-v^2 := by
    rw [col]
    simp only [mate, base, Matrix.adjugate_fin_three, Matrix.cons_val, Matrix.of_apply]
    ring
  have hz : norm (base b W u v c) (A 0 2) (A 1 2) (A 2 2) = d := by
    rw [col,hd]
    simp only [mate, base, Matrix.adjugate_fin_three, Matrix.cons_val, Matrix.of_apply]
    ring
  have h₀₁ : A 0 1 = 0 := by
    by_contra h
    linarith only [hs,hy,away hbig hd hw hp (by omega) h (A 1 1) (A 2 1)]
  have h₀₂ : A 0 2 = 0 := by
    by_contra h
    linarith only [hs,hg',hz,away hbig hd hw hp (by omega) h (A 1 2) (A 2 2)]
  rw [h₀₁,(plane hd u v c _ _).1] at hy
  rw [h₀₂,(plane hd u v c _ _).1] at hz
  have hpair : d*A 2 2*A 2 1 +
      (W*v-12*u)*(A 2 2*A 1 1+A 1 2*A 2 1)+(24*c-v^2)*A 1 2*A 1 1 = W*v-12*u := by
    have h := congrArg (fun G : Mat => G 2 1) he
    simp only [mate,base,Matrix.adjugate_fin_three,Matrix.mul_apply,Matrix.transpose_apply,
      Fin.sum_univ_three,Matrix.cons_val,Matrix.of_apply,h₀₁,h₀₂,zero_mul,mul_zero] at h
    rw [hd]
    linarith only [h]
  obtain ⟨hsign,h₁₂,h₂₁,h₁₁⟩ := binary_rigid ht₀ ht' hg' hz hy hpair
  have hdet := congrArg Matrix.det he
  rw [det_adjugate,hM',det_mul,det_mul,det_transpose,det_adjugate,hM,
    Fintype.card_fin,show (3:ℕ)-1 = 2 by decide] at hdet
  have ha : A.det^2 = 1 := by
    apply mul_left_cancel₀ (show (2*p)^2 ≠ 0 from pow_ne_zero _ (by omega))
    linarith only [hdet]
  have heq : A.det = A 0 0 := by
    rw [det_fin_three,h₀₁,h₀₂,h₁₂,h₂₁,h₁₁]
    rcases hsign with h|h <;> rw [h] <;> ring
  rw [heq] at ha
  have hf : (A 0 0-1)*(A 0 0+1) = 0 := by linarith only [ha]
  have h₀ : A 0 0 = 1 ∨ A 0 0 = -1 := by
    rcases mul_eq_zero.mp hf with h|h <;> omega
  have hp' : p = (24*b-W^2)*c-6*u^2+W*u*v-b*v^2 := by
    rw [hd] at hp
    linarith only [hp]
  have hW : 5*W = A 2 2*(A 0 0*W-12*A 1 0) := by
    apply mul_left_cancel₀ (show 2*p ≠ 0 by omega)
    have h := congrArg (fun G : Mat => (24*b-W^2)*G 0 1 - (W*v-12*u)*G 0 2) he
    simp only [mate,base,Matrix.adjugate_fin_three,Matrix.mul_apply,Matrix.transpose_apply,
      Fin.sum_univ_three,Matrix.cons_val,Matrix.of_apply,h₀₁,h₀₂,h₁₂,h₂₁,h₁₁,
      mul_zero] at h
    rw [hp']
    linarith only [h]
  have hv : 5*v = A 2 2*(A 0 0*v-12*A 2 0) := by
    apply mul_left_cancel₀ (show 2*p ≠ 0 by omega)
    have h := congrArg (fun G : Mat => (24*c-v^2)*G 0 2 - (W*v-12*u)*G 0 1) he
    simp only [mate,base,Matrix.adjugate_fin_three,Matrix.mul_apply,Matrix.transpose_apply,
      Fin.sum_univ_three,Matrix.cons_val,Matrix.of_apply,h₀₁,h₀₂,h₁₂,h₂₁,h₁₁,
      mul_zero] at h
    rw [hp']
    linarith only [h]
  apply column_obstruction hpr hb hd hp
  rcases hsign with h|h <;> rcases h₀ with e|e <;>
    rw [h,e] at hW hv <;> omega

private def shear (m : ℤ) : Mat := !![1,0,0; 0,1,0; 0,m,1]

private theorem shear_inv (m : ℤ) : shear m * shear (-m) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shear,Matrix.mul_apply,Fin.sum_univ_three]

private theorem shift (b W u v c m : ℤ) :
    (base b W (u-2*b*m) (v-W*m) (c-u*m+b*m^2)).adjugate =
      (shear m)ᵀ * (base b W u v c).adjugate * shear m := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [base,shear,Matrix.adjugate_fin_three,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

private theorem shift_mate (b W u v c m : ℤ) :
    (mate b W (u-2*b*m) (v-W*m) (c-u*m+b*m^2)).adjugate =
      (shear m)ᵀ * (mate b W u v c).adjugate * shear m := by
  unfold mate
  rw [← shift]
  congr 2 <;> ring

/-- Recenter the marked plane in both completions by the same shear.
This removes the reduction hypothesis from the inequivalence statement. -/
theorem inequivalent (hbig : 300 ≤ d) (hd : d = 24*b-W^2)
    (hw : 1 ≤ W ∧ W ≤ 6) (hp : d*c = p+6*u^2-W*u*v+b*v^2)
    (hpr : Prime p) (hsize : d^2 ≤ p) :
    ¬ ∃ A : Mat, (mate b W u v c).adjugate =
        Aᵀ * (base b W u v c).adjugate * A := by
  rintro ⟨A,he⟩
  obtain ⟨m,hl,hr⟩ := axis_center (show 0 < d by omega) (W*v-12*u)
  have ht : 2*|W*(v-W*m)-12*(u-2*b*m)| ≤ d := by
    rw [show W*(v-W*m)-12*(u-2*b*m) = d*m+(W*v-12*u) by rw [hd]; ring]
    rcases le_total 0 (d*m+(W*v-12*u)) with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      linarith only [hl]
  have hp' : d*(c-u*m+b*m^2) =
      p+6*(u-2*b*m)^2-W*(u-2*b*m)*(v-W*m)+b*(v-W*m)^2 := by
    rw [hd] at hp ⊢
    linarith only [hp]
  apply inequivalent_centered hbig hd hw hp' hpr hsize ht
  let B := shear (-m)*A*shear m
  have hB : shear m * B = A * shear m := by
    unfold B
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, shear_inv, Matrix.one_mul]
  refine ⟨B, ?_⟩
  rw [shift_mate, he, shift]
  calc
    _ = (A*shear m)ᵀ * (base b W u v c).adjugate * (A*shear m) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [← hB]
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]

end GrossCrossings.Directional.LongAxis
