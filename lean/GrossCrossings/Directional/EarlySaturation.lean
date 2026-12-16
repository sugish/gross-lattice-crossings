import GrossCrossings.Directional.PairTail

/-!
# Early saturation of a transferred pair

For a defect modulo m, choose the centered representative of the
coefficient along the first vector. At a tie, choose its sign to make
the cross term nonpositive. The resulting norm n satisfies
4n ≤ 4g + m²d. On the left one coefficient is 1. On the right the
vector is divisible by m. This produces a strict primitive excess if
n < p, using uniqueness up to sign at such norms.
-/

namespace GrossCrossings.Directional.WitnessBridge

variable {M N : Mat} {P : ℕ} {v w : Point} {p d g l k t a h b i m : ℤ}

/-- The coefficient of the first vector modulo m. At an endpoint we
choose the sign so that the mixed term in ||w-bv||² is nonpositive. -/
private theorem centered (i a : ℤ) (hm : 2 ≤ m) :
    ∃ b j : ℤ, i = b + m*j ∧ -m ≤ 2*b ∧ 2*b ≤ m ∧
      (2*b = m ∨ 2*b = -m → 0 ≤ b*a) := by
  have h₀ : 0 < m := by omega
  have hr := Int.emod_nonneg i h₀.ne'
  have hr' := Int.emod_lt_of_pos i h₀
  have he := Int.emod_add_mul_ediv i m
  by_cases h : 2*(i%m) < m ∨ (2*(i%m) = m ∧ 0 ≤ a)
  · refine ⟨i%m,i/m,he.symm,by omega,by omega,?_⟩
    intro h'
    exact mul_nonneg hr (by omega)
  · refine ⟨i%m-m,i/m+1,?_,by omega,by omega,?_⟩
    · linarith only [he]
    intro h'
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem centered_bound (hd : 0 < d) (hm : 2 ≤ m) (ha : 4*a^2 ≤ d^2)
    (hl : -m ≤ 2*b) (hr : 2*b ≤ m)
    (he : 2*b = m ∨ 2*b = -m → 0 ≤ b*a) :
    4*(g + b^2*d - 2*b*a) ≤ 4*g + m^2*d := by
  by_cases ht : 2*b = m ∨ 2*b = -m
  · have hsq : m^2 = 4*b^2 := by
      rcases ht with h|h <;> linarith only [congrArg (fun z : ℤ => z^2) h]
    rw [hsq]
    linarith only [he ht]
  have ha₁ : -d ≤ 2*a := by by_contra! h; nlinarith only [ha,h,hd]
  have ha₂ : 2*a ≤ d := by by_contra! h; nlinarith only [ha,h,hd]
  rcases le_total 0 b with hb|hb
  · have hs : 4*b^2+4*b ≤ m^2 := by
      nlinarith only [hm,hb,show 2*b+1 ≤ m by omega]
    linarith only [mul_le_mul_of_nonneg_left ha₁ hb,mul_le_mul_of_nonneg_right hs hd.le]
  · have hs : 4*b^2-4*b ≤ m^2 := by
      nlinarith only [hm,hb,show -2*b+1 ≤ m by omega]
    linarith only [mul_le_mul_of_nonpos_left ha₂ hb,mul_le_mul_of_nonneg_right hs hd.le]

private theorem left_value (hm : RightForm p M) (basis : BasisValues M d g l t)
    (x : ℤ) : norm M (x,1,0) = g+x^2*d+2*x*t := by
  obtain ⟨r,hr,_⟩ := hm.area (1,0,0) (0,1,0)
  have h := hr.pm.2
  rw [basis.axis,basis.first] at h
  change norm M (1,-1,0) = _ at h
  rw [basis.diff] at h
  have e := hr x 1
  rw [basis.axis,basis.first,show r=t by omega] at e
  simp only [one_smul, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
    Prod.mk_add_mk, add_zero, zero_add] at e
  rw [e]
  ring

private theorem nonprimitive (hm : 2 ≤ m) (z : Point) : ¬ sixPrimitive (m • z) := by
  intro hv
  have h : ∀ j : ℤ, m.natAbs ∣ (m • j).natAbs := by
    intro j
    rw [smul_eq_mul, Int.natAbs_mul]
    exact dvd_mul_right _ _
  have hc := Nat.dvd_gcd (h z.1) (Nat.dvd_gcd (h z.2.1) (h z.2.2))
  simp only [sixPrimitive, Prod.smul_fst, Prod.smul_snd] at hv
  rw [hv] at hc
  have := Nat.le_of_dvd (by decide : 0 < 1) hc
  omega

theorem missing_of_multiple (hp : Prime p) (hpos : 0 < p) (hn : RightForm p N)
    (hm : 2 ≤ m) (z : Point) (he : norm N (m • z) = d) (hs : d < p) :
    ¬ occurs N d := by
  rintro ⟨u,hu,hu'⟩
  rcases short_unique hp hpos hn (hu'.trans he.symm) (he ▸ hs) with h₁ | h₂
  · rw [h₁] at hu
    exact nonprimitive hm z hu
  · rw [h₂, ← smul_neg] at hu
    exact nonprimitive hm (-z) hu

/-- A defect gives a specific short norm in the primitive left shell
and a nonprimitive representative of the same norm on the right.
The modulus m need not be prime. -/
theorem defect_witness (hm : RightForm p M) (basis : BasisValues M d g l t)
    (hd : 0 < d) (ht : 4*t^2 ≤ d^2)
    (hv : norm N v = d) (hw : norm N w = g)
    (hr : restriction N v w a) (ha : a = t ∨ a = -t)
    {z : Point} (hmod : 2 ≤ m) (he : w = i • v + m • z) :
    ∃ (n : ℤ) (y : Point), 0 < n ∧ 4*n ≤ 4*g+m^2*d ∧
      occurs M n ∧ norm N (m • y) = n := by
  obtain ⟨b,j,hj,hl,hu,hend⟩ := centered i a hmod
  have ha' : 4*a^2 ≤ d^2 := by rcases ha with e|e <;> rw [e] <;> linarith only [ht]
  have hx : ∃ x : ℤ, norm M (x,1,0) = g+b^2*d-2*b*a := by
    rcases ha with e|e
    · exact ⟨-b, by rw [left_value hm basis,e]; ring⟩
    · exact ⟨b, by rw [left_value hm basis,e]; ring⟩
  obtain ⟨x,hx⟩ := hx
  refine ⟨_,j • v + z,?_,centered_bound hd hmod ha' hl hu hend,⟨(x,1,0),by simp [sixPrimitive],hx⟩,?_⟩
  · rw [←hx]
    apply lt_of_le_of_ne (hm.nonneg _) (Ne.symm ?_)
    intro hz
    have heq := hm.definite _ hz
    simp at heq
  · have hy : m • (j • v + z) = (-b) • v + (1:ℤ) • w := by
      rw [he,hj,one_smul,add_smul,mul_smul,smul_add,neg_smul,←add_assoc,neg_add_cancel_left]
    rw [hy,hr,hv,hw]
    ring

/-- If n is short, a multiple on the right rules out every primitive
right representative. If n is not short, the same bound holds with
p in place of the first excess. -/
theorem defect_cutoff (hp : P.Prime) (hm : Admissible P M) (hn : Admissible P N)
    (basis : BasisValues M d g l t) (before : Before M N h)
    (hd : 0 < d) (ht : 4*t^2 ≤ d^2)
    (hv : norm N v = d) (hw : norm N w = g)
    (hr : restriction N v w a) (ha : a = t ∨ a = -t)
    {z : Point} (hmod : 2 ≤ m) (he : w = i • v + m • z) :
    4 * min h (P:ℤ) ≤ 4*g+m^2*d := by
  obtain ⟨n,y,hpos,hn',⟨x,hx,hx'⟩,hy⟩ :=
    defect_witness (right_of_admissible hp.pos hm) basis hd ht hv hw hr ha hmod he
  suffices min h (P:ℤ) ≤ n by omega
  by_cases hs : n < (P:ℤ)
  · have missing := missing_of_multiple (Nat.prime_iff_prime_int.mp hp)
      (by exact_mod_cast hp.pos) (right_of_admissible hp.pos hn) hmod y hy hs
    exact min_le_of_left_le (before.by_missing (fun r _ => shell_finite hp.pos hm r)
      hpos hx hx' missing)
  exact min_le_of_right_le (le_of_not_gt hs)

/-- Saturation for every right-hand realization with the indicated
pairing, not just one preferred pair of vectors. -/
theorem early_saturation_of_cutoff (hp : P.Prime) (hm : Admissible P M)
    (hn : Admissible P N) (a₀ : PairProjection P d g l k t)
    (basis : BasisValues M d g l t) (before : Before M N h)
    (hv : norm N v = d) (hw : norm N w = g)
    (hr : restriction N v w a) (ha : a = t ∨ a = -t)
    (hs : 4*g+k*d < 4 * min h (P:ℤ)) : ¬ defect v w := by
  rintro ⟨m,i,z,hmod,he⟩
  have hb := defect_cutoff hp hm hn basis before a₀.pos a₀.centered hv hw hr ha hmod he
  have heq : norm N v * norm N w - a^2 = 4*(P:ℤ)*k := by
    rw [hv,hw]
    rcases ha with e|e <;> rw [e] <;> linarith only [a₀.first]
  have hsq := index_square (right_of_admissible hp.pos hn) hr
    (by exact_mod_cast hp.pos) heq he
  exact (not_le.mpr hs) (hb.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (Int.le_of_dvd a₀.index_pos hsq) a₀.pos.le) _))

/-- A defect forces k ≥ 4, so g + kd/4 ≤ kg/2 whenever a defect exists.
In particular the bound 4kg ≤ H can be weakened to kg ≤ 2H. -/
theorem early_saturation (hp : P.Prime) (hm : Admissible P M)
    (hn : Admissible P N) (a₀ : PairProjection P d g l k t)
    (basis : BasisValues M d g l t) (before : Before M N h)
    (hv : norm N v = d) (hw : norm N w = g)
    (hr : restriction N v w a) (ha : a = t ∨ a = -t)
    {H : ℝ} (hsmall : H < P) (hlate : H < h) (hs : (k:ℝ)*g ≤ 2*H) :
    ¬ defect v w := by
  intro bad
  apply early_saturation_of_cutoff hp hm hn a₀ basis before hv hw hr ha _ bad
  obtain ⟨m,i,z,hmod,he⟩ := bad
  have heq : norm N v * norm N w - a^2 = 4*(P:ℤ)*k := by
    rw [hv,hw]
    rcases ha with e|e <;> rw [e] <;> linarith only [a₀.first]
  have hsq := index_square (right_of_admissible hp.pos hn) hr
    (by exact_mod_cast hp.pos) heq he
  have hk : 4 ≤ k := by nlinarith only [Int.le_of_dvd a₀.index_pos hsq,hmod]
  have hg := a₀.pos.trans_le a₀.minimum
  have hb : 4*g+k*d ≤ 2*k*g := by
    linarith only [mul_le_mul_of_nonneg_right hk hg.le,
      mul_le_mul_of_nonneg_left a₀.minimum a₀.index_pos.le]
  have hz : H < ((min h (P:ℤ) : ℤ):ℝ) := by
    rw [Int.cast_min,Int.cast_natCast]
    exact lt_min hlate hsmall
  have hs' : k*g < 2*min h (P:ℤ) := by
    exact_mod_cast hs.trans_lt (mul_lt_mul_of_pos_left hz (by norm_num : (0:ℝ)<2))
  linarith only [hb,hs']

/-- A transferred pair supplied by the second branch of pair_tail can
be used directly in a saturated basis extension. -/
theorem TailPlane.saturated (plane : TailPlane N P d g k t)
    (hp : P.Prime) (hm : Admissible P M) (hn : Admissible P N)
    (a₀ : PairProjection P d g l k t) (basis : BasisValues M d g l t)
    (before : Before M N h)
    {H : ℝ} (hsmall : H < P) (hlate : H < h) (hs : (k:ℝ)*g ≤ 2*H) :
    ∃ v w a, v ∈ shell N d ∧ w ∈ shell N g ∧ restriction N v w a ∧
      (a = t ∨ a = -t) ∧ d*g-a^2 = 4*(P:ℤ)*k ∧ ¬ defect v w := by
  obtain ⟨v,w,r,hv,hw,hr,ha,he,_⟩ := plane
  exact ⟨v,w,r,hv,hw,hr,ha,he,
    early_saturation hp hm hn a₀ basis before hv.2 hw.2 hr ha hsmall hlate hs⟩

/-- No volume cutoff or three-norm condition is needed if g is known to
be below the cutoff. The stronger numerical hypothesis 4kg ≤ H itself
already implies this. -/
theorem early_saturated_plane (hp : P.Prime) (hm : Admissible P M) (hn : Admissible P N)
    (a₀ : PairProjection P d g l k t) (basis : BasisValues M d g l t)
    (before : Before M N h)
    {H : ℝ} (hsmall : H < P) (hlate : H < h) (hs : 4*(k:ℝ)*g ≤ H) :
    ∃ v w a, v ∈ shell N d ∧ w ∈ shell N g ∧ restriction N v w a ∧
      (a = t ∨ a = -t) ∧ d*g-a^2 = 4*(P:ℤ)*k ∧ ¬ defect v w := by
  have hg := a₀.pos.trans_le a₀.minimum
  have hkg : (g:ℝ) ≤ (k:ℝ)*g := by
    have h₁ : 1 ≤ k := a₀.index_pos
    exact_mod_cast le_mul_of_one_le_left hg.le h₁
  have hg₀ : (0:ℝ) < g := by exact_mod_cast hg
  have hgh : (g:ℝ) ≤ H := by linarith
  have hgp : g < (P:ℤ) := by exact_mod_cast hgh.trans_lt hsmall
  have hgh' : g < h := by exact_mod_cast hgh.trans_lt hlate
  have occd : occurs N d := by
    by_contra miss
    have := before.by_missing (fun r _ => shell_finite hp.pos hm r) a₀.pos
      (by simp [sixPrimitive]) basis.axis miss
    exact not_le.mpr (a₀.minimum.trans_lt hgh') this
  have occg : occurs N g := by
    by_contra miss
    exact not_le.mpr hgh' (before.by_missing (fun r _ => shell_finite hp.pos hm r) hg
      (by simp [sixPrimitive]) basis.first miss)
  have plane := tail_plane (Nat.prime_iff_prime_int.mp hp) (by exact_mod_cast hp.pos)
    (right_of_admissible hp.pos hn) a₀ hgp occd occg
  exact plane.saturated hp hm hn a₀ basis before hsmall hlate (by linarith)

end GrossCrossings.Directional.WitnessBridge
