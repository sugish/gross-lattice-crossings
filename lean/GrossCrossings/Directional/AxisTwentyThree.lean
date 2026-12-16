import GrossCrossings.Directional.AxisWitnessBridge
import GrossCrossings.Directional.OffPlane

/-!
# The two blocks at axis norm 23

For a centered root t of t² = -8p modulo 23 set 23c = p + 3t².
Use last-column entries (t,0) and (9t,0) on the two blocks.
The resulting lifts differ from the zero-first-entry presentation in
the short-axis proof. The first block has a centered unit lift already.
-/

namespace GrossCrossings.Directional
open Matrix WitnessBridge

namespace TwentyThree

def left (c t : ℤ) := polar c 2 1 3 t 0
def right (c t : ℤ) := polar (c+21*t^2) 1 1 6 (9*t) 0
def height (c t : ℤ) := 8*c-t^2

structure Data (p : ℕ) (c t : ℤ) : Prop where
  prime : p.Prime
  size : 4096 ≤ p
  root : 1 ≤ t ∧ t ≤ 11
  value : (p:ℤ) = 23*c-3*t^2

variable {p : ℕ} {c t : ℤ}

theorem Data.models (a : Data p c t) :
    Admissible p (left c t) ∧ Admissible p (right c t) := by
  refine ⟨⟨?_,⟨c,2,1,3,t,0,rfl⟩, Or.inl ⟨?_,?_⟩⟩,
    ⟨?_,⟨c+21*t^2,1,1,6,9*t,0,rfl⟩, Or.inl ⟨?_,?_⟩⟩⟩
  all_goals simp only [left,right,polar,Matrix.det_fin_three,Matrix.adjugate_fin_three,
    Matrix.cons_val,Matrix.of_apply,a.value]
  all_goals norm_num <;> ring

theorem Data.bounds (a : Data p c t) :
    23*height c t = 8*(p:ℤ)+t^2 ∧ 23 < height c t ∧ height c t < (p:ℤ) := by
  have he : 23*height c t = 8*(p:ℤ)+t^2 := by rw [height,a.value]; ring
  obtain ⟨ht,ht'⟩ := a.root
  have hs : 4096 ≤ (p:ℤ) := by exact_mod_cast a.size
  refine ⟨he,?_,?_⟩ <;> nlinarith

private theorem expandL (a : Data p c t) (x y z : ℤ) :
    23*norm (left c t) (x,y,z) =
      4*(p:ℤ)*(3*x^2-1*x*y+2*y^2)+(23*z-6*t*x+t*y)^2 := by
  simp only [WitnessBridge.norm,Glue.value,left,polar,Matrix.adjugate_fin_three,
    Matrix.cons_val,Matrix.of_apply,a.value]
  ring

private theorem expandR (a : Data p c t) (x y z : ℤ) :
    23*norm (right c t) (x,y,z) =
      4*(p:ℤ)*(6*x^2-1*x*y+1*y^2)+(23*z-108*t*x+9*t*y)^2 := by
  simp only [WitnessBridge.norm,Glue.value,right,polar,Matrix.adjugate_fin_three,
    Matrix.cons_val,Matrix.of_apply,a.value]
  ring

private theorem small_projection (a : Data p c t) {k b x y s : ℤ}
    (hk : 1 ≤ k) (hb : 3 ≤ b) (hkb : k ≤ b)
    (h : 4*(p:ℤ)*(b*x^2-1*x*y+k*y^2)+s^2 ≤ 8*(p:ℤ)+t^2) :
    x = 0 ∧ (y = 0 ∨ y = 1 ∨ y = -1) := by
  have hs : 4096 ≤ (p:ℤ) := by exact_mod_cast a.size
  have ht : t^2 ≤ 121 := by obtain ⟨h₁,h₂⟩ := a.root; nlinarith
  have hf : b*x^2-1*x*y+k*y^2 ≤ 2 := by
    by_contra! h'
    have h₁ := mul_le_mul_of_nonneg_left
      (show 3 ≤ b*x^2-1*x*y+k*y^2 by omega) (show 0 ≤ 4*(p:ℤ) by omega)
    linarith only [hs,h₁,h,sq_nonneg s,ht]
  have hx : x = 0 := by
    by_contra hn
    have := projected_off_plane (by omega : 0 < k) hkb (by nlinarith : (1:ℤ)^2 ≤ k^2) hn y
    omega
  refine ⟨hx,?_⟩
  rw [hx] at hf
  have hy : y^2 ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg y)]
  by_contra! h'
  obtain ⟨h₀,h₁,h₂⟩ := h'
  rcases (show y ≤ -2 ∨ 2 ≤ y by omega) with hl|hl <;> nlinarith

private theorem centered (a : Data p c t) (z : ℤ) :
    t^2 ≤ (23*z+t)^2 := by
  obtain ⟨h₁,h₂⟩ := a.root
  rcases lt_trichotomy z 0 with hz|hz|hz
  · have h : t ≤ -(23*z+t) := by omega
    exact (pow_le_pow_left₀ (by omega : 0 ≤ t) h 2).trans_eq (neg_sq _)
  · simp [hz]
  · exact pow_le_pow_left₀ (by omega) (by omega) 2

private theorem earlier (a : Data p c t) {x y z : ℤ}
    (h : norm (left c t) (x,y,z) < height c t) : x = 0 ∧ y = 0 := by
  have h' := mul_lt_mul_of_pos_left h (by decide : (0:ℤ)<23)
  rw [expandL a,a.bounds.1] at h'
  obtain ⟨rfl,hy⟩ := small_projection a (by decide) (by decide) (by decide) h'.le
  refine ⟨rfl,?_⟩
  rcases hy with rfl|rfl|rfl
  · rfl
  · linarith only [h',centered a z]
  · linarith only [h',centered a (-z)]

/-- Both models have primitive minimum 23, attained along their common axis. -/
theorem Data.minimum (a : Data p c t) :
    IsLeast {n : ℤ | occurs (left c t) n} 23 ∧
    IsLeast {n : ℤ | occurs (right c t) n} 23 := by
  have hs : 4096 ≤ (p:ℤ) := by exact_mod_cast a.size
  constructor
  · refine ⟨⟨(0,0,1),by simp [sixPrimitive],?_⟩,?_⟩
    · linarith only [expandL a 0 0 1]
    rintro n ⟨⟨x,y,z⟩,hprim,hv⟩
    by_contra! hn
    obtain ⟨rfl,rfl⟩ := earlier a (hv.trans_lt (hn.trans a.bounds.2.1))
    simp [sixPrimitive] at hprim
    have hz : z = 1 ∨ z = -1 := by omega
    rcases hz with rfl|rfl
    · linarith only [hv,hn,expandL a 0 0 1]
    · linarith only [hv,hn,expandL a 0 0 (-1)]
  · refine ⟨⟨(0,0,1),by simp [sixPrimitive],?_⟩,?_⟩
    · linarith only [expandR a 0 0 1]
    rintro n ⟨⟨x,y,z⟩,hprim,hv⟩
    by_contra! hn
    have h' := expandR a x y z
    rw [hv] at h'
    obtain ⟨rfl,hy⟩ := small_projection a (by decide) (by decide) (by decide)
      (h'.symm.le.trans (by linarith only [hn,hs,sq_nonneg t]))
    rcases hy with rfl|rfl|rfl
    · simp [sixPrimitive] at hprim
      have hz : z = 1 ∨ z = -1 := by omega
      rcases hz with rfl|rfl <;> linarith only [h',hn]
    · linarith only [h',hn,hs,sq_nonneg (23*z-108*t*0+9*t*1)]
    · linarith only [h',hn,hs,sq_nonneg (23*z-108*t*0+9*t*(-1))]

private theorem forbidden_square (a : Data p c t) (s : ℤ)
    (h : s^2 = 4*(p:ℤ)+t^2) : False := by
  have hp : 4096 ≤ (p:ℤ) := by exact_mod_cast a.size
  obtain ⟨ht,ht'⟩ := a.root
  have hs : -(p:ℤ) < s ∧ s < (p:ℤ) := by
    have he : s^2 < (p:ℤ)^2 := by nlinarith
    constructor <;> by_contra! h' <;> nlinarith
  have hd : 4*(p:ℤ) ∣ s^2-t^2 := by rw [h,add_sub_cancel_right]
  rcases short_sign (Nat.prime_iff_prime_int.mp a.prime) (by omega) hs (by omega) hd
    with rfl|e
  · linarith
  · rw [e] at h
    linarith

theorem Data.missed (a : Data p c t) :
    count (right c t) (height c t) = 0 := by
  have hs : shell (right c t) (height c t) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro ⟨x,y,z⟩ ⟨hprim,h⟩
    change norm (right c t) (x,y,z) = height c t at h
    have h' := expandR a x y z
    rw [h,a.bounds.1] at h'
    obtain ⟨rfl,hy⟩ := small_projection a (by decide) (by decide) (by decide) h'.symm.le
    rcases hy with rfl|rfl|rfl
    · simp [sixPrimitive] at hprim
      have hz : z = 1 ∨ z = -1 := by omega
      rcases hz with rfl|rfl <;> linarith only [h',a.bounds.1,a.bounds.2.1]
    · exact forbidden_square a (23*z+9*t) (by linarith only [h'])
    · exact forbidden_square a (23*z-9*t) (by linarith only [h'])
  change (shell (right c t) (height c t)).ncard = 0
  rw [hs,Set.ncard_empty]

theorem Data.own (a : Data p c t) :
    count (left c t) (height c t) = 2 := by
  have h : norm (left c t) (0,1,0) = height c t := by
    linarith only [expandL a 0 1 0,a.bounds.1]
  have hs : shell (left c t) (height c t) = {(0,1,0),(0,-1,0)} := by
    ext v
    rw [Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨_,hv⟩
      apply short_unique (Nat.prime_iff_prime_int.mp a.prime)
        (by exact_mod_cast a.prime.pos) (right_of_admissible a.prime.pos a.models.1)
        (hv.trans h.symm)
      exact h.trans_lt a.bounds.2.2
    · rintro (rfl|rfl)
      · exact ⟨by simp [sixPrimitive],h⟩
      · exact ⟨by simp [sixPrimitive],by linarith only [expandL a 0 (-1) 0,a.bounds.1]⟩
  change (shell (left c t) (height c t)).ncard = 2
  rw [hs]
  exact Set.ncard_pair (by decide)

/-- The first positive difference is exactly two at (8p+t²)/23. -/
theorem Data.first (a : Data p c t) :
    IsLeast {n : ℤ | 0 < n ∧ count (right c t) n < count (left c t) n}
      (height c t) := by
  refine ⟨⟨lt_trans (by decide : (0:ℤ)<23) a.bounds.2.1,?_⟩,?_⟩
  · rw [a.own,a.missed]
    decide
  rintro n ⟨_,hlt⟩
  by_contra! hsmall
  apply not_le.mpr hlt
  apply Set.ncard_le_ncard _ (shell_finite a.prime.pos a.models.2 n)
  rintro ⟨x,y,z⟩ ⟨hprim,hv⟩
  change norm (left c t) (x,y,z) = n at hv
  obtain ⟨rfl,rfl⟩ := earlier a (hv.trans_lt hsmall)
  refine ⟨hprim,?_⟩
  rw [←hv]
  linarith only [expandR a 0 0 z,expandL a 0 0 z]

end TwentyThree

/-- Every centered root supplies a lower bound for every covering cutoff. -/
theorem via_twenty_three_root {p B : ℕ} {t : ℤ} (hp : p.Prime)
    (hsize : 4096 ≤ p) (ht : 1 ≤ t ∧ t ≤ 11) (hr : 23 ∣ 8*(p:ℤ)+t^2)
    (covers : Covers p B) : 8*(p:ℤ)+t^2 ≤ 23*(B:ℤ) := by
  obtain ⟨n,hn⟩ := hr
  obtain ⟨c,hc⟩ : ∃ c : ℤ, (p:ℤ) = 23*c-3*t^2 := by
    refine ⟨((p:ℤ)+3*t^2)/23,?_⟩
    omega
  have a : TwentyThree.Data p c t := ⟨hp,hsize,ht,hc⟩
  have h := a.first
  rcases covers _ _ a.models.1 a.models.2 with hi|⟨m,hm,hB,hd⟩
  · exact ((ne_of_lt h.1.2) (congrFun hi.2.symm _)).elim
  · have := (h.2 (show 0<m ∧ _ from ⟨hm,hd⟩)).trans hB
    linarith only [this,a.bounds.1]

/-- The maximal correction is attained in the progression 5 modulo 23. -/
theorem via_twenty_three {p B : ℕ} (hp : p.Prime) (hsize : 4096 ≤ p)
    (hr : p % 23 = 5) (covers : Covers p B) : 8*p+121 ≤ 23*B := by
  have h := via_twenty_three_root (t:=11) hp hsize (by decide) (by norm_num; omega) covers
  norm_num at h
  exact_mod_cast h

end GrossCrossings.Directional
