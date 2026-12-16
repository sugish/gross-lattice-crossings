import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.LSeries.PrimesInAP
import GrossCrossings.Directional.AxisWitnessBridge
import GrossCrossings.Directional.IsometricCounts

/-!
# Ordered first excesses for many completions of one marked plane

Take 6 ≤ k < a < b and p = 4kab - a - b. In particular a = k+1
gives the progression p = (4ka-1)b - a. The labels are the positive
representatives t < k with t² ≡ 1 mod 4k. The proofs work for each
label and each pair of distinct labels independently of how they were
enumerated. Primality is only needed to exclude the same short norm
in a different completion.
-/

open Matrix
namespace GrossCrossings.Directional.Many

structure Parameters (k a b : ℤ) : Prop where
  index : 6 ≤ k
  first : k < a
  second : a < b

structure Label (k t : ℤ) : Prop where
  pos : 1 ≤ t
  small : t < k
  root : 4*k ∣ t^2-1

def primeValue (k a b : ℤ) := 4*k*a*b-a-b
def side (k a : ℤ) := 4*k*a-1
def shift (k t : ℤ) := (t^2-1)/(4*k)
def matrix (k a b t : ℤ) : Mat :=
  polar k (b+shift k t) (2*shift k t) (a+shift k t) t t
def height (k a b t : ℤ) := 4*a*b+4*(a+b)*shift k t
def form (k a b t x y z : ℤ) := Glue.value (matrix k a b t).adjugate x y z

variable {k a b s t x y z : ℤ} {P : ℕ}

theorem progression (k a b : ℤ) : primeValue k a b = side k a * b - a := by
  unfold primeValue side
  ring

theorem plane_area (k a b : ℤ) : side k a * side k b - 1 = 4*k*primeValue k a b := by
  unfold primeValue side
  ring

theorem Label.relation (T : Label k t) : 4*k*shift k t = t^2-1 :=
  Int.mul_ediv_cancel' T.root

theorem height_formula (T : Label k t) (a b : ℤ) :
    height k a b t = 4*a*b+(a+b)*(t^2-1)/k := by
  have hk : k ≠ 0 := by have := T.pos; have := T.small; omega
  rw [show (a+b)*(t^2-1) = (4*(a+b)*shift k t)*k by rw [←T.relation]; ring,
    Int.mul_ediv_cancel _ hk]
  rfl

theorem height_eq (T : Label k t) (a b : ℤ) :
    k*height k a b t = primeValue k a b + (a+b)*t^2 := by
  unfold height primeValue
  linarith only [congrArg (fun z : ℤ => (a+b)*z) T.relation]

theorem completion (T : Label k t) (a b : ℤ) :
    (matrix k a b t).det = 2*primeValue k a b ∧
    markedGram (matrix k a b t) = (side k b,side k a,1) := by
  simp only [matrix,entries,side,primeValue,Prod.mk.injEq]
  simp only [polar,det_fin_three,Matrix.cons_val,Matrix.of_apply]
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [T.relation,congrArg (fun z : ℤ => (a+b)*z) T.relation]

theorem formula (T : Label k t) (a b x y z : ℤ) :
    form k a b t x y z =
      side k a*x^2+2*x*y+side k b*y^2-4*t*z*(a*x+b*y)+height k a b t*z^2 := by
  simp only [form,Glue.value,matrix,polar,adjugate_fin_three,Matrix.cons_val,
    Matrix.of_apply,side,height]
  linarith only [congrArg (fun v : ℤ => (x-y)^2*v) T.relation]

theorem Parameters.pos (F : Parameters k a b) : 0 < k ∧ 0 < a ∧ 0 < b :=
  by have := F.index; have := F.first; have := F.second; omega

theorem Parameters.lower (F : Parameters k a b) : 4*k^2*b ≤ primeValue k a b := by
  obtain ⟨hk,_,hb⟩ := F.pos
  have h₁ := mul_le_mul_of_nonneg_left (show k+1 ≤ a from F.first) (mul_nonneg hk.le hb.le)
  have h₂ := mul_le_mul_of_nonneg_right F.index hb.le
  unfold primeValue
  linarith only [h₁,h₂,hb,F.second]

theorem Parameters.sides (F : Parameters k a b) :
    1 < side k a ∧ side k a < side k b ∧ side k b < primeValue k a b := by
  obtain ⟨hk,ha,hb⟩ := F.pos
  unfold side
  refine ⟨?_,?_,?_⟩
  · have hka : 1 ≤ k*a := mul_pos hk ha
    linarith only [hka]
  · linarith only [mul_lt_mul_of_pos_left F.second hk]
  · linarith only [F.lower,mul_le_mul_of_nonneg_right
      (show k ≤ k^2 by nlinarith only [hk]) hb.le]

theorem Parameters.positive (F : Parameters k a b) : 0 < primeValue k a b :=
  lt_trans (by decide : (0:ℤ)<1) (F.sides.1.trans (F.sides.2.1.trans F.sides.2.2))

theorem admissible (F : Parameters k a b) (T : Label k t)
    (hp : (P:ℤ) = primeValue k a b) : Admissible P (matrix k a b t) := by
  obtain ⟨hdet,hmark⟩ := completion T a b
  refine ⟨by rwa [hp], ⟨k,b+shift k t,2*shift k t,a+shift k t,t,t,rfl⟩, Or.inr ⟨?_,?_⟩⟩
  · change 0 < 2*k
    linarith only [F.index]
  · rw [show (matrix k a b t).adjugate 0 0 = side k a from
      congrArg (fun v => v.2.1) hmark]
    linarith only [F.sides.1]

theorem height_bounds (F : Parameters k a b) (T : Label k t) :
    0 < height k a b t ∧ height k a b t < primeValue k a b ∧
    primeValue k a b < k*height k a b t ∧ 2*k*height k a b t < 3*primeValue k a b := by
  obtain ⟨hk,ha,hb⟩ := F.pos
  have ht : 0 < t := T.pos
  have hs := height_eq T a b
  have hlo : primeValue k a b < k*height k a b t := by
    rw [hs]
    exact lt_add_of_pos_right _ (mul_pos (add_pos ha hb) (sq_pos_of_pos ht))
  have hv : 0 < height k a b t := pos_of_mul_pos_right (F.positive.trans hlo) hk.le
  have h₁ := mul_lt_mul_of_pos_left (show t^2 < k^2 by nlinarith only [ht,T.small])
    (add_pos ha hb)
  have h₂ := mul_lt_mul_of_pos_right F.second (sq_pos_of_pos hk)
  have hhi : 2*k*height k a b t < 3*primeValue k a b := by
    linarith only [hs,h₁,h₂,F.lower]
  exact ⟨hv,by linarith only [hhi,mul_le_mul_of_nonneg_right F.index hv.le,hv],hlo,hhi⟩

theorem height_order (F : Parameters k a b) (S : Label k s) (T : Label k t) (h : s < t) :
    height k a b s < height k a b t := by
  obtain ⟨hk,ha,hb⟩ := F.pos
  apply lt_of_mul_lt_mul_left _ hk.le
  rw [height_eq S,height_eq T]
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (show s^2 < t^2 by nlinarith only [S.pos,h]) (add_pos ha hb)) _

/-- One coordinate of the strict nearest-lift comparison. -/
private theorem unit_term (T : Label k t) (ha : 0 < a) (x z : ℤ)
    (hz : z = 1 ∨ z = -1) :
    (4*a*(k-t)-2)*|x| ≤ (side k a-1)*x^2-4*a*t*z*x := by
  have ht : 0 < t := T.pos
  have hk := ht.trans T.small
  have hsq : |x| ≤ x^2 := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
      nlinarith only [h]
    · rw [abs_of_nonpos h]
      nlinarith only [h]
  have hzx : z*x ≤ |x| := by
    rcases hz with rfl|rfl
    · simpa using (le_abs_self x)
    · simpa using (neg_le_abs x)
  have hka : 1 ≤ k*a := mul_pos hk ha
  unfold side
  linarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4*k*a-2 by linarith),
    mul_le_mul_of_nonneg_left hzx (show 0 ≤ 4*a*t by positivity)]

/-- The bound at both heights 1 and -1. The two coefficients are
at least 2 even when t = k-1. -/
theorem unit_gap (F : Parameters k a b) (T : Label k t) (x y : ℤ)
    (hz : z = 1 ∨ z = -1) :
    (4*a*(k-t)-2)*|x| + (4*b*(k-t)-2)*|y| ≤
      form k a b t x y z - height k a b t := by
  rw [formula T,show z^2=1 by rcases hz with rfl|rfl <;> norm_num]
  linarith only [unit_term T F.pos.2.1 x z hz,unit_term T F.pos.2.2 y z hz,sq_nonneg (x+y)]

theorem unit_strict (F : Parameters k a b) (T : Label k t)
    (hz : z = 1 ∨ z = -1) (hxy : x ≠ 0 ∨ y ≠ 0) :
    height k a b t < form k a b t x y z := by
  have hcoeff {u : ℤ} (hu : 0 < u) : 2 ≤ 4*u*(k-t)-2 := by
    have h : 1 ≤ u*(k-t) := mul_pos hu (sub_pos.mpr T.small)
    linarith only [h]
  have hsum : 0 < |x| + |y| := by
    rcases hxy with hx|hy
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr hx) (abs_nonneg _)
    · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr hy)
  linarith only [unit_gap F T x y hz,hsum,
    mul_le_mul_of_nonneg_right (hcoeff F.pos.2.1) (abs_nonneg x),
    mul_le_mul_of_nonneg_right (hcoeff F.pos.2.2) (abs_nonneg y)]

theorem vertical_bound (F : Parameters k a b) (T : Label k t) (x y z : ℤ) :
    primeValue k a b * z^2 ≤ k * form k a b t x y z := by
  let U := 2*k*x-t*z
  let V := 2*k*y-t*z
  have hcomp : 4*k*(k*form k a b t x y z - primeValue k a b*z^2) =
      (side k a - 1)*U^2 + (side k b - 1)*V^2 + (U+V)^2 := by
    rw [formula T]
    unfold U V side
    linarith only [congrArg (fun v : ℤ => 4*k*z^2*v) (height_eq T a b)]
  have hd := F.sides.1
  have he := hd.trans F.sides.2.1
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*k by linarith only [F.index])
  rw [hcomp]
  exact add_nonneg (add_nonneg (mul_nonneg (by omega) (sq_nonneg _))
    (mul_nonneg (by omega) (sq_nonneg _))) (sq_nonneg _)

theorem small_z (F : Parameters k a b) (S : Label k s) (T : Label k t)
    (hv : form k a b t x y z ≤ height k a b s) : z = 0 ∨ z = 1 ∨ z = -1 := by
  by_contra hz
  have hsq : 4 ≤ z^2 := by
    rcases (show z ≤ -2 ∨ 2 ≤ z by omega) with h|h <;> nlinarith only [h]
  linarith only [vertical_bound F T x y z,mul_le_mul_of_nonneg_left hv F.pos.1.le,
    (height_bounds F S).2.2.2,mul_le_mul_of_nonneg_left hsq F.positive.le,F.positive]

/-- All integer vectors are considered. The two minimizers are primitive. -/
theorem off_plane_minimum (F : Parameters k a b) (T : Label k t)
    (x y : ℤ) (hz : z ≠ 0) :
    height k a b t ≤ form k a b t x y z ∧
    (form k a b t x y z = height k a b t ↔ x = 0 ∧ y = 0 ∧ (z = 1 ∨ z = -1)) := by
  have he : x = 0 ∧ y = 0 ∧ (z = 1 ∨ z = -1) → form k a b t x y z = height k a b t := by
    rintro ⟨rfl,rfl,rfl|rfl⟩ <;> rw [formula T] <;> ring
  have hb : form k a b t x y z ≤ height k a b t → x = 0 ∧ y = 0 ∧ (z = 1 ∨ z = -1) := by
    intro hv
    have hu := (small_z F T T hv).resolve_left hz
    have hh : ¬(x ≠ 0 ∨ y ≠ 0) := fun h => (not_lt.mpr hv) (unit_strict F T hu h)
    exact ⟨by omega,by omega,hu⟩
  exact ⟨le_of_not_gt (fun h => (ne_of_lt h) (he (hb h.le))),fun e => hb e.le,he⟩

private def Short (p D n r : ℤ) : Prop :=
  -p < r ∧ r < p ∧ 4*p ∣ D*n-r^2

private theorem Short.sign {p D n r u : ℤ} (hr : Short p D n r) (hu : Short p D n u)
    (hp : Prime p) (hpos : 0 < p) : r = u ∨ r = -u := by
  apply WitnessBridge.short_sign hp hpos ⟨hr.1,hr.2.1⟩ ⟨hu.1,hu.2.1⟩
  rw [show r^2-u^2 = (D*n-u^2)-(D*n-r^2) by ring]
  exact dvd_sub hu.2.2 hr.2.2

private theorem pairings {n : ℤ} (F : Parameters k a b) (T : Label k t)
    (hP : (P:ℤ) = primeValue k a b) (hn : n < (P:ℤ)) (hv : form k a b t x y z = n) :
    Short P (side k a) n (side k a*x+y-2*a*t*z) ∧
    Short P (side k b) n (x+side k b*y-2*b*t*z) := by
  have hp : 0 < P := by have := F.positive; omega
  have H := WitnessBridge.right_of_admissible hp (admissible F T hP)
  obtain ⟨_,hd,he⟩ := F.sides
  constructor
  · obtain ⟨r,hr,hdiv⟩ := H.area (1,0,0) (x,y,z)
    have h := hr.pm.1
    change form k a b t (1+x) (0+y) (0+z) =
      form k a b t 1 0 0 + form k a b t x y z + 2*r at h
    simp only [formula T] at h
    have e : r = side k a*x+y-2*a*t*z := by linarith only [h]
    have hu : WitnessBridge.norm (matrix k a b t) (1,0,0) = side k a := by
      change form k a b t 1 0 0 = _
      rw [formula T]
      ring
    change WitnessBridge.norm (matrix k a b t) (x,y,z) = n at hv
    rw [hu,hv,e] at hdiv
    have hs := H.small_pair hr (by omega) (by omega)
    rw [e] at hs
    exact ⟨hs.1,hs.2,hdiv⟩
  · obtain ⟨r,hr,hdiv⟩ := H.area (0,1,0) (x,y,z)
    have h := hr.pm.1
    change form k a b t (0+x) (1+y) (0+z) =
      form k a b t 0 1 0 + form k a b t x y z + 2*r at h
    simp only [formula T] at h
    have e : r = x+side k b*y-2*b*t*z := by linarith only [h]
    have hu : WitnessBridge.norm (matrix k a b t) (0,1,0) = side k b := by
      change form k a b t 0 1 0 = _
      rw [formula T]
      ring
    change WitnessBridge.norm (matrix k a b t) (x,y,z) = n at hv
    rw [hu,hv,e] at hdiv
    have hs := H.small_pair hr (by omega) (by omega)
    rw [e] at hs
    exact ⟨hs.1,hs.2,hdiv⟩

private theorem clamp {m : ℤ} (ha : 0 < a) (S : Label k s) (T : Label k t)
    (hz : z = 0 ∨ z = 1 ∨ z = -1)
    (he : m - 2*a*t*z = -(2*a*s) ∨ m - 2*a*t*z = -(-(2*a*s))) :
    |m| ≤ side k a - 3 := by
  have hs₁ := mul_le_mul_of_nonneg_left S.pos ha.le
  have ht₁ := mul_le_mul_of_nonneg_left T.pos ha.le
  have hs₂ := mul_le_mul_of_nonneg_left (show s+1 ≤ k from S.small) ha.le
  have ht₂ := mul_le_mul_of_nonneg_left (show t+1 ≤ k from T.small) ha.le
  have ha₁ : 1 ≤ a := ha
  rw [abs_le,side]
  rcases hz with rfl|rfl|rfl <;> rcases he with h|h <;> constructor <;>
    linarith only [hs₁,ht₁,hs₂,ht₂,ha₁,h]

private theorem vanish {D : ℤ} (hd : 1 < D)
    (hx : |D*x+y| ≤ D-3) (hy : |y| ≤ |x|) : x = 0 := by
  have h : D*|x| ≤ D-3+|x| := by
    calc
      D*|x| = |D*x| := by rw [abs_mul,abs_of_pos (by omega : 0 < D)]
      _ = |D*x+y + -y| := by ring_nf
      _ ≤ |D*x+y|+|-y| := abs_add_le _ _
      _ ≤ D-3+|x| := by rw [abs_neg]; exact add_le_add hx hy
  by_contra hne
  have h₁ : 1 ≤ |x| := abs_pos.mpr hne
  linarith only [h,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ D-1 by omega)]

/-- The height of one label is missed entirely by every other label.
Both short pairings transfer up to independent signs. Their bounds
force both horizontal coordinates to vanish, even at height zero. -/
theorem missed (F : Parameters k a b) (S : Label k s) (T : Label k t)
    (hp : P.Prime) (hP : (P:ℤ) = primeValue k a b) (hne : s ≠ t) (x y z : ℤ) :
    form k a b t x y z ≠ height k a b s := by
  intro hv
  have hz := small_z F S T hv.le
  have hn : height k a b s < (P:ℤ) := by rw [hP]; exact (height_bounds F S).2.1
  obtain ⟨h₁,h₂⟩ := pairings F T hP hn hv
  obtain ⟨h₃,h₄⟩ := pairings F S hP hn (x:=0) (y:=0) (z:=1) (by rw [formula S]; ring)
  simp only [mul_zero,zero_add,zero_sub,mul_one] at h₃ h₄
  have hpr := Nat.prime_iff_prime_int.mp hp
  have hpos : (0:ℤ) < P := by exact_mod_cast hp.pos
  have hx := clamp F.pos.2.1 S T hz (h₁.sign h₃ hpr hpos)
  have hy := clamp F.pos.2.2 S T hz (h₂.sign h₄ hpr hpos)
  rw [add_comm x] at hy
  have hxy : x = 0 ∧ y = 0 := by
    rcases le_total |y| |x| with hl|hl
    · have hh := vanish F.sides.1 hx hl
      exact ⟨hh,by rw [hh,abs_zero] at hl; exact abs_nonpos_iff.mp hl⟩
    · have hh := vanish (F.sides.1.trans F.sides.2.1) hy hl
      exact ⟨by rw [hh,abs_zero] at hl; exact abs_nonpos_iff.mp hl,hh⟩
  rw [hxy.1,hxy.2,formula T] at hv
  have hne' : height k a b s ≠ height k a b t := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact (height_order F S T h).ne
    · exact (height_order F T S h).ne'
  rcases hz with rfl|rfl|rfl
  · linarith only [hv,(height_bounds F S).1]
  · exact hne' (by linarith only [hv])
  · exact hne' (by linarith only [hv])

/-- Exactly two signed primitive vectors at one's own height.
Uniqueness below p rules out any additional in-plane contribution. -/
theorem own_count (F : Parameters k a b) (S : Label k s)
    (hp : P.Prime) (hP : (P:ℤ) = primeValue k a b) :
    count (matrix k a b s) (height k a b s) = 2 := by
  let M := matrix k a b s
  have he : WitnessBridge.norm M (0,0,1) = height k a b s := by
    change form k a b s 0 0 1 = _
    rw [formula S]
    ring
  have hs : WitnessBridge.shell M (height k a b s) = {(0,0,1),(0,0,-1)} := by
    ext v
    rw [Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨_,hv⟩
      apply WitnessBridge.short_unique (Nat.prime_iff_prime_int.mp hp)
        (by exact_mod_cast hp.pos) (WitnessBridge.right_of_admissible hp.pos
          (admissible F S hP)) (hv.trans he.symm)
      rw [he,hP]
      exact (height_bounds F S).2.1
    · rintro (rfl|rfl)
      · exact ⟨by simp [sixPrimitive],he⟩
      · refine ⟨by simp [sixPrimitive],?_⟩
        change form k a b s 0 0 (-1) = _
        rw [formula S]
        ring
  change (WitnessBridge.shell M (height k a b s)).ncard = 2
  rw [hs]
  exact Set.ncard_pair (by decide)

/-- For every ordered pair of different labels the first positive
excess is exactly two. The opposite direction follows by swapping the
labels and replacing h_s by h_t, even if h_t > h_s. -/
theorem first_excess (F : Parameters k a b) (S : Label k s) (T : Label k t)
    (hp : P.Prime) (hP : (P:ℤ) = primeValue k a b) (hne : s ≠ t) :
    IsLeast {n : ℤ | 0 < n ∧ count (matrix k a b t) n < count (matrix k a b s) n}
      (height k a b s) ∧
    count (matrix k a b s) (height k a b s) = 2 ∧
    count (matrix k a b t) (height k a b s) = 0 := by
  have hs := own_count F S hp hP
  have ht : count (matrix k a b t) (height k a b s) = 0 := by
    have h : WitnessBridge.shell (matrix k a b t) (height k a b s) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ⟨x,y,z⟩ ⟨_,hv⟩
      exact missed F S T hp hP hne x y z hv
    change (WitnessBridge.shell (matrix k a b t) (height k a b s)).ncard = 0
    rw [h,Set.ncard_empty]
  refine ⟨⟨⟨(height_bounds F S).1,by omega⟩,?_⟩,hs,ht⟩
  rintro n ⟨_,hlt⟩
  by_contra! hsmall
  apply not_le.mpr hlt
  apply Set.ncard_le_ncard _ (WitnessBridge.shell_finite hp.pos (admissible F T hP) n)
  rintro ⟨x,y,z⟩ ⟨hprim,hv⟩
  change form k a b s x y z = n at hv
  have hz : z = 0 := by
    by_contra hne'
    exact not_le.mpr hsmall ((off_plane_minimum F S x y hne').1.trans_eq hv)
  refine ⟨hprim,?_⟩
  change form k a b t x y z = n
  rw [hz,formula T]
  rw [hz,formula S] at hv
  simpa using hv

theorem inequivalent (F : Parameters k a b) (S : Label k s) (T : Label k t)
    (hp : P.Prime) (hP : (P:ℤ) = primeValue k a b) (hne : s ≠ t) :
    ¬ ∃ Q : Mat, (matrix k a b t).adjugate =
      Qᵀ * (matrix k a b s).adjugate * Q := by
  rintro ⟨Q,hq⟩
  have hu := Int.isUnit_iff.mpr (adjugate_isometry_det hp.pos
    (admissible F S hP).1 (admissible F T hP).1 hq)
  have he := count_eq_of_isometry hu hq
  obtain ⟨_,hs,ht⟩ := first_excess F S T hp hP hne
  rw [he,ht] at hs
  contradiction

/-- Dirichlet's theorem supplies arbitrarily large primes for the same
k and a, so every label and every comparison holds simultaneously. -/
theorem infinitely_many (hk : 6 ≤ k) (ha : k < a) :
    Set.Infinite {P : ℕ | P.Prime ∧ ∃ b : ℤ, Parameters k a b ∧
      (P:ℤ) = primeValue k a b ∧
      (∀ t : ℤ, Label k t → Admissible P (matrix k a b t)) ∧
      ∀ s t : ℤ, Label k s → Label k t → s ≠ t →
        IsLeast {n : ℤ | 0 < n ∧ count (matrix k a b t) n < count (matrix k a b s) n}
          (height k a b s) ∧
        count (matrix k a b s) (height k a b s) = 2 ∧
        count (matrix k a b t) (height k a b s) = 0} := by
  have ha' : 0 < a := by omega
  have hd : 0 < side k a := by
    have hka : 1 ≤ k*a := mul_pos (by omega) ha'
    unfold side
    linarith only [hka]
  let q := (side k a).toNat
  have hq : (q:ℤ) = side k a := Int.toNat_of_nonneg hd.le
  have hc : IsCoprime (-a) (q:ℤ) := by
    refine ⟨-4*k,-1,?_⟩
    rw [hq,side]
    ring
  apply Set.infinite_iff_exists_gt.mpr
  intro n
  obtain ⟨p,hp,hprime,hres⟩ := Nat.forall_exists_prime_gt_and_zmodEq
    (max n (side k a * a).toNat) (show q ≠ 0 by omega) hc
  obtain ⟨b,hb⟩ := Int.modEq_iff_dvd.mp hres.symm
  rw [hq] at hb
  have hP : (p:ℤ) = primeValue k a b := by rw [progression]; omega
  have F : Parameters k a b := by
    refine ⟨hk,ha,?_⟩
    by_contra! hu
    have := mul_le_mul_of_nonneg_left hu hd.le
    omega
  exact ⟨p,⟨hprime,b,F,hP,fun _ T => admissible F T hP,
    fun _ _ S T h => first_excess F S T hprime hP h⟩,by omega⟩

/-- At k = 6 the labels 1 and 5 give first excesses 280 and 348.
The determinant parameter is the prime 1663. -/
theorem example_six :
    IsLeast {n : ℤ | 0 < n ∧ count (matrix 6 7 10 5) n < count (matrix 6 7 10 1) n} 280 ∧
    IsLeast {n : ℤ | 0 < n ∧ count (matrix 6 7 10 1) n < count (matrix 6 7 10 5) n} 348 := by
  have hp : Nat.Prime 1663 := by decide +kernel
  have F : Parameters 6 7 10 := by constructor <;> decide
  have S : Label 6 1 := by constructor <;> decide
  have T : Label 6 5 := by constructor <;> decide
  exact ⟨(first_excess F S T hp (by decide) (by decide)).1,
    (first_excess F T S hp (by decide) (by decide)).1⟩

/-- At k = 30 there are exactly four labels, hence twelve ordered
comparisons for a single prime. -/
theorem example_thirty :
    Nat.Prime 133853 ∧ (133853:ℤ) = primeValue 30 31 36 ∧
    (∀ t : ℤ, Label 30 t ↔ t ∈ [1,11,19,29]) ∧
    ([1,11,19,29] : List ℤ).map (height 30 31 36) = [4464,4732,5268,6340] ∧
    ∀ s t : ℤ, s ∈ [1,11,19,29] → t ∈ [1,11,19,29] → s ≠ t →
      IsLeast {n : ℤ | 0 < n ∧ count (matrix 30 31 36 t) n < count (matrix 30 31 36 s) n}
        (height 30 31 36 s) := by
  have hp : Nat.Prime 133853 := by norm_num
  have F : Parameters 30 31 36 := by constructor <;> decide
  have check : ∀ i : Fin 30,
      (1 ≤ (i.val:ℤ) ∧ (4:ℤ)*30 ∣ (i.val:ℤ)^2-1) ↔ (i.val:ℤ) ∈ [1,11,19,29] :=
    by decide +kernel
  have labels : ∀ t : ℤ, Label 30 t ↔ t ∈ [1,11,19,29] := by
    intro t
    constructor
    · intro T
      have h := T.small
      have h' := T.pos
      let i : Fin 30 := ⟨t.toNat,by omega⟩
      have e : (i.val:ℤ) = t := Int.toNat_of_nonneg (by omega)
      have hi := check i
      rw [e] at hi
      exact hi.mp ⟨T.pos,T.root⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl|rfl|rfl) <;> constructor <;> decide
  exact ⟨hp,by decide,labels,by decide,fun s t hs ht h =>
    (first_excess F ((labels s).mpr hs) ((labels t).mpr ht) hp (by decide) h).1⟩

end GrossCrossings.Directional.Many
