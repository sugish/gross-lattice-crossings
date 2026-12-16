import GrossCrossings.Directional.AxisWitnessBridge

/-!
# Two geometric alternatives in the tail of a first excess

The cutoff H is real and the first excess h is integral. Only the one-sided
comparison of primitive counts below h is used. The projection basis and
the three-norm obstruction for distinct types are geometric inputs.
-/

namespace GrossCrossings.Directional

/-- Data of a centered lift of a reduced projected basis. No maximizing
property, lower bound on the axis, or conclusion about h is required. -/
structure PairProjection (p d g l k t : ℤ) : Prop where
  pos : 0 < d
  minimum : d ≤ g
  index_pos : 0 < k
  reduced : 3*k^2 ≤ d
  centered : 4*t^2 ≤ d^2
  first : d*g = 4*p*k+t^2
  completion : 4*k*l ≤ 4*p+k*(d+g)

variable {p d g l k t b W u h : ℤ}

/-- Recover both projection bounds directly from the two lift equations. -/
theorem PairProjection.of_lifts (hp : 0 < p) (hd : 0 < d) (hg : d ≤ g)
    (hk : 0 < k) (hb : k ≤ b) (hw : W^2 ≤ k^2) (hdet : d = 4*k*b-W^2)
    (h₁ : d*g = 4*p*k+t^2) (h₂ : d*l = 4*p*b+u^2)
    (ht : 4*t^2 ≤ d^2) (hu : 4*u^2 ≤ d^2) : PairProjection p d g l k t := by
  refine ⟨hd,hg,hk,?_,ht,h₁,?_⟩
  · linarith only [hdet,hw,mul_le_mul_of_nonneg_left hb hk.le]
  apply le_of_mul_le_mul_left _ hd
  linarith only [congrArg (fun n => p*n) hdet, congrArg (fun n => k*n) h₁,
    congrArg (fun n => k*n) h₂, mul_le_mul_of_nonneg_left hw hp.le,
    mul_le_mul_of_nonneg_left hu hk.le, mul_nonneg hk.le (sq_nonneg t)]

theorem EntranceData.pairProjection (a : EntranceData p h d k b W g l t u)
    (hp : 0 < p) (hd : 0 < d) : PairProjection p d g l k t := by
  apply PairProjection.of_lifts hp hd a.minimum a.pos a.red a.cross a.det a.first a.second _ a.u_le
  linarith only [mul_nonneg (sub_nonneg.mpr a.t_le)
    (show 0 ≤ d+2*t by linarith only [hd,a.t_nonneg])]

/-- Keeping g in the volume estimate gives the short-axis branch directly. -/
theorem PairProjection.volume (a : PairProjection p d g l k t) :
    27*d*g^2 ≤ 256*p^2 := by
  have hg := a.pos.trans_le a.minimum
  have hs : 3*d*g ≤ 16*p*k := by
    linarith only [a.first,a.centered,mul_le_mul_of_nonneg_left a.minimum a.pos.le]
  have h₀ : 0 ≤ 3*d*g := mul_nonneg (by linarith only [a.pos]) hg.le
  apply le_of_mul_le_mul_left _ a.pos
  linarith only [mul_le_mul hs hs h₀ (h₀.trans hs),
    mul_le_mul_of_nonneg_left a.reduced (sq_nonneg p)]

theorem PairProjection.late_completion {z : ℤ} (a : PairProjection p d g l k t)
    (hg : g < z) (hl : z ≤ l) : k*z < 2*p := by
  linarith only [a.completion, mul_le_mul_of_nonneg_left hl a.index_pos.le,
    mul_lt_mul_of_pos_left (show d+g < 2*z by linarith only [a.minimum,hg]) a.index_pos]

namespace WitnessBridge

variable {M N : Mat} {P : ℕ}

/-- The right occurrence can be nonsaturated. Every index defect has
square dividing k. The Gram determinant is positive when p,k are positive. -/
def TailPlane (N : Mat) (p d g k t : ℤ) : Prop :=
  ∃ v w a, v ∈ shell N d ∧ w ∈ shell N g ∧ restriction N v w a ∧
    (a = t ∨ a = -t) ∧ d*g-a^2 = 4*p*k ∧
    ∀ (i m : ℤ) (z : Point), w = i • v + m • z → m^2 ∣ k

theorem tail_plane (hp : Prime p) (hpos : 0 < p) (hn : RightForm p N)
    (a : PairProjection p d g l k t) (hg : g < p)
    (hv : occurs N d) (hw : occurs N g) : TailPlane N p d g k t := by
  obtain ⟨v,hv⟩ := hv
  obtain ⟨w,hw⟩ := hw
  have ev : norm N v = d := hv.2
  have ew : norm N w = g := hw.2
  obtain ⟨r,hr,hrd⟩ := hn.area v w
  rw [ev,ew] at hrd
  have hd := a.minimum.trans_lt hg
  have ht : -p < t ∧ t < p := by
    have := a.pos
    constructor <;> by_contra! he <;> nlinarith [a.centered]
  have hs : r = t ∨ r = -t := by
    apply short_sign hp hpos (hn.small_pair hr (by omega) (by omega)) ht
    rw [show r^2-t^2 = 4*p*k - (d*g-r^2) by linarith only [a.first]]
    exact dvd_sub (dvd_mul_right _ _) hrd
  have he : d*g-r^2 = 4*p*k := by
    rcases hs with e|e <;> rw [e] <;> linarith only [a.first]
  exact ⟨v,w,r,hv,hw,hr,hs,he, fun _ _ _ eq =>
    index_square hn hr hpos (by rw [ev,ew,he]) eq⟩

private theorem Before.inherit (before : Before M N h) (hp : 0 < P)
    (hm : Admissible P M) {n : ℤ} {v : Point}
    (hn : 0 < n) (ht : n < h) (hv : sixPrimitive v) (he : norm M v = n) :
    occurs N n := by
  by_contra missing
  exact (not_le.mpr ht) (before.by_missing (fun r _ => shell_finite hp hm r) hn hv he missing)

/-- A cutoff satisfying H³ ≥ 27p² is strictly past the shortest axis.
The first branch gives the stronger constant 256/27 in place of 10. -/
theorem pair_tail (hp : P.Prime) (hm : Admissible P M) (hn : Admissible P N)
    (a : PairProjection P d g l k t) (basis : BasisValues M d g l t)
    (rigid : ThreeNorms P N d g l) (before : Before M N h)
    {H : ℝ} (hsize : 27*(P:ℝ)^2 ≤ H^3) (hsmall : H < P) (hlate : H < h) :
    (d:ℝ) < H ∧ occurs N d ∧
      ((H < g ∧ 27*(d:ℝ)*H^2 < 256*(P:ℝ)^2 ∧ (d:ℝ) < 10*(P/H)^2) ∨
       ((g:ℝ) ≤ H ∧ TailPlane N P d g k t ∧ H < l ∧ k < P ∧
          k * min h (P:ℤ) < 2*(P:ℤ) ∧ (k:ℝ) < 2*P/H)) := by
  have hp' : (1:ℝ) ≤ P := by exact_mod_cast hp.one_lt.le
  have hH : 2 < H := by
    by_contra! h
    have : H^3 ≤ 8 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (H+1))]
    nlinarith
  have hd : 0 < (d:ℝ) := by exact_mod_cast a.pos
  have hdg : (d:ℝ) ≤ g := by exact_mod_cast a.minimum
  have hvol : 27*(d:ℝ)*g^2 ≤ 256*(P:ℝ)^2 := by exact_mod_cast a.volume
  have hdH : (d:ℝ) < H := by
    by_contra! he
    have h₁ : H^2 ≤ (g:ℝ)^2 := by nlinarith
    have h₂ := mul_le_mul he h₁ (sq_nonneg H) hd.le
    nlinarith only [hvol,hsize,h₂,sq_pos_of_pos (show 0 < (P:ℝ) by linarith)]
  have occ := before.inherit hp.pos hm a.pos (by exact_mod_cast hdH.trans hlate)
    (by simp [sixPrimitive]) basis.axis
  refine ⟨hdH,occ,?_⟩
  rcases lt_or_ge H (g:ℝ) with hg|hg
  · have h₃ : 27*(d:ℝ)*H^2 < 256*(P:ℝ)^2 :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left (by nlinarith) (by positivity)) hvol
    refine Or.inl ⟨hg,h₃,?_⟩
    rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (by nlinarith : 0 < H^2)]
    linarith only [h₃,sq_nonneg (P:ℝ)]
  have hgp : g < (P:ℤ) := by exact_mod_cast hg.trans_lt hsmall
  have hgh : g < h := by exact_mod_cast hg.trans_lt hlate
  have occ' := before.inherit hp.pos hm (a.pos.trans_le a.minimum) hgh
    (by simp [sixPrimitive]) basis.first
  have plane := tail_plane (Nat.prime_iff_prime_int.mp hp) (by exact_mod_cast hp.pos)
    (right_of_admissible hp.pos hn) a hgp occ occ'
  have hl : min h (P:ℤ) ≤ l := by
    by_contra! ht
    have hl0 : 0 < l := by
      have hM := right_of_admissible hp.pos hm
      have hl₀ := hM.nonneg (0,0,1)
      rw [basis.second] at hl₀
      by_contra! bad
      have hz := hM.definite (0,0,1) (basis.second.trans (by omega))
      exact (by decide : ((0,0,1) : Point) ≠ 0) hz
    exact rigid (a.minimum.trans_lt hgp) hgp (by omega) occ.ordinary occ'.ordinary
      (before.inherit hp.pos hm hl0 (by omega) (by simp [sixPrimitive]) basis.second).ordinary
  have hi := a.late_completion (lt_min hgh hgp) hl
  have hz : H < ((min h (P:ℤ) : ℤ):ℝ) := by
    rw [Int.cast_min, Int.cast_natCast]
    exact lt_min hlate hsmall
  have hk : (k:ℝ)*H < 2*P := by
    apply lt_trans (mul_lt_mul_of_pos_left hz (by exact_mod_cast a.index_pos))
    exact_mod_cast hi
  have hkp : k < (P:ℤ) := by
    have : (k:ℝ) < P := by
      linarith only [hk,mul_lt_mul_of_pos_left hH (show (0:ℝ)<k by exact_mod_cast a.index_pos)]
    exact_mod_cast this
  exact Or.inr ⟨hg,plane,hz.trans_le (by exact_mod_cast hl),hkp,hi,
    (lt_div_iff₀ (by linarith : 0 < H)).mpr hk⟩

end WitnessBridge
end GrossCrossings.Directional
