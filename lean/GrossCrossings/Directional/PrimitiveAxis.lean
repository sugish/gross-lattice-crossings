import GrossCrossings.Directional.SaturatedExtension
import GrossCrossings.Directional.PolarMoves

/-!
# Putting a represented primitive vector on the last axis

Two applications of Bézout complete the chosen vector to a basis.
The marked-pair transport then puts it in the first slot. Exchanging
slots zero and two puts its norm in the leading polar minor, preserving
every primitive count. The vector need not be shortest.
-/

open Matrix
namespace GrossCrossings.Directional
open WitnessBridge

private theorem split_gcd (y z : ℤ) :
    ∃ r s a b : ℤ, y = (Int.gcd y z : ℤ)*r ∧ z = (Int.gcd y z : ℤ)*s ∧
      r*a + s*b = 1 := by
  by_cases hg : Int.gcd y z = 0
  · obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp hg
    exact ⟨1,0,1,0,by simp,by simp,by simp⟩
  obtain ⟨r,hr⟩ := Int.gcd_dvd_left y z
  obtain ⟨s,hs⟩ := Int.gcd_dvd_right y z
  refine ⟨r,s,y.gcdA z,y.gcdB z,hr,hs,?_⟩
  apply mul_left_cancel₀ (show (Int.gcd y z : ℤ) ≠ 0 by exact_mod_cast hg)
  rw [mul_add,← mul_assoc,← mul_assoc,← hr,← hs,mul_one,← Int.gcd_eq_gcd_ab]

/-- The two free columns give an oriented integral basis, including when
both trailing coordinates of the given vector vanish. -/
theorem primitiveAxis_basis {v : Point} (hv : sixPrimitive v) :
    ∃ w z : Point, (!![v.1,w.1,z.1; v.2.1,w.2.1,z.2.1; v.2.2,w.2.2,z.2.2] : Mat).det = 1 := by
  obtain ⟨x,y,z⟩ := v
  let g : ℤ := Int.gcd y z
  have hg : Int.gcd x g = 1 := by
    simpa only [sixPrimitive,g,Int.gcd_def,Int.natAbs_natCast] using hv
  obtain ⟨r,s,a,b,hr,hs,hab⟩ := split_gcd y z
  change y = g*r at hr
  change z = g*s at hs
  let i := Int.gcdA x g
  let j := Int.gcdB x g
  have hij : x*i + g*j = 1 := by
    dsimp only [i,j]
    rw [← Int.gcd_eq_gcd_ab,hg]
    rfl
  refine ⟨(-j,i*r,i*s), (0,-b,a), ?_⟩
  simp only [det_fin_three, Matrix.cons_val, Matrix.of_apply]
  rw [hr,hs]
  calc
    _ = (x*i+g*j)*(r*a+s*b) := by ring
    _ = 1 := by rw [hij,hab,one_mul]

private theorem minor_nonneg {p : ℕ} {N : Mat} {v w : Point} {t : ℤ}
    (hp : 0 < p) (hn : Admissible p N) (hr : restriction N v w t)
    (hd : 0 < norm N v) : 0 ≤ norm N v * norm N w - t^2 := by
  have h := (right_of_admissible hp hn).nonneg ((-t) • v + norm N v • w)
  rw [hr] at h
  apply nonneg_of_mul_nonneg_right _ hd
  linarith only [h]

/-- Move the specified primitive vector to the third coordinate of a
polar model. The binary leading block is positive definite. -/
theorem primitiveAxis_of_vector {p : ℕ} {N : Mat} {V : Point}
    (hp : 0 < p) (hN : Admissible p N) (hV : sixPrimitive V) :
    ∃ c k W b v u : ℤ, (polar c k W b v u).det = 2*(p:ℤ) ∧
      count (polar c k W b v u) = count N ∧ 0 < k ∧ 4*k*b-W^2 = norm N V := by
  have hf := right_of_admissible hp hN
  have hd : 0 < norm N V := by
    refine lt_of_le_of_ne (hf.nonneg V) ?_
    intro h
    exact prim_not_twice hV ⟨0, by rw [smul_zero]; exact hf.definite V h.symm⟩
  obtain ⟨w,z,hz⟩ := primitiveAxis_basis hV
  obtain ⟨a,hr,_⟩ := restrictions_of_admissible hN V w
  obtain ⟨k,c,v,b,u,W,R,hdet,hm,hadj⟩ :=
    SaturatedExtension.of_columns (z := z) hN hr hz
  have hcount := count_eq_of_isometry
    (Int.isUnit_iff.mpr (adjugate_isometry_det hp hN.1 hdet hadj)) hadj
  have ha := area_polar k c v b u W
  rw [hdet] at ha
  have hg := minor_nonneg hp hN hr hd
  have hpos : 0 ≤ 2*k*(2*(p:ℤ)) := by
    rw [← ha,area]
    simp only [markedGram,Prod.mk.injEq] at hm
    rw [hm.1,hm.2.1,hm.2.2]
    exact hg
  have hk : 0 ≤ 2*k := nonneg_of_mul_nonneg_left hpos (by omega)
  rw [entries,Prod.mk.injEq,Prod.mk.injEq] at hm
  have he : 4*k*b-W^2 = norm N V := by linarith only [hm.2.1]
  have hk' : 0 < k := by
    by_contra! hn
    have hzero : k = 0 := by omega
    rw [hzero] at he
    linarith only [he,hd,sq_nonneg W]
  obtain ⟨hdet',hc'⟩ := swap02 k c v b u W
  exact ⟨c,k,W,b,u,v,hdet'.trans hdet,hc'.trans hcount.symm,hk',he⟩

/-- A primitive occurrence suffices to start binary reduction. -/
theorem primitiveAxis {p : ℕ} {N : Mat} {d : ℤ}
    (hp : 0 < p) (hN : Admissible p N) (ho : WitnessBridge.occurs N d) :
    ∃ c k W b v u : ℤ, (polar c k W b v u).det = 2*(p:ℤ) ∧
      count (polar c k W b v u) = count N ∧ 0 < k ∧ 4*k*b-W^2 = d := by
  obtain ⟨V,hV,rfl⟩ := ho
  exact primitiveAxis_of_vector hp hN hV

end GrossCrossings.Directional
