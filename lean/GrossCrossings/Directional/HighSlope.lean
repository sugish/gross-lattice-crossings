import GrossCrossings.Directional.AxisBound
import GrossCrossings.Directional.SlopeCutoff
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Reduced binary blocks above the one-quarter slope

For a centered shortest-axis calculation the finite bound retains the
additive error d. Thus the hypothesis giving a strict slope is 4(h-d)>p.
The list is a list of numerical candidates. Realizability by a pair of
distinct types is a separate question.
-/
namespace GrossCrossings.Directional

/-- Data as in AxisData, with a nonnegative reduced cross coefficient
and without the lower cutoff on the discriminant. -/
structure HighAxisData (p d k b W g l t u : ℤ) : Prop where
  prime_pos : 0 < p
  pos : 0 < k
  red : k ≤ b
  cross_nonneg : 0 ≤ W
  cross_le : W ≤ k
  det : d = 4*k*b-W^2
  first : d*g = 4*p*k+t^2
  second : d*l = 4*p*b+u^2
  t_nonneg : 0 ≤ t
  t_le : 2*t ≤ d
  u_le : 4*u^2 ≤ d^2

variable {p d k b W g l t u h : ℤ}

def blockPrimitive (k b W : ℤ) : Prop :=
  Nat.gcd k.natAbs (Nat.gcd b.natAbs W.natAbs) = 1

theorem HighAxisData.base (a : HighAxisData p d k b W g l t u) :
    3*k*b ≤ d ∧ 0 < d := by
  have hsq : W^2 ≤ k^2 := by
    nlinarith only [a.cross_nonneg, a.cross_le, a.pos]
  have h : 3*k*b ≤ d := by
    linarith only [a.det, hsq, mul_le_mul_of_nonneg_left a.red a.pos.le]
  exact ⟨h,lt_of_lt_of_le (mul_pos (by linarith only [a.pos]) (a.pos.trans_le a.red)) h⟩

/-- For k at least six, even the completing slope 4b/d is at most 2/9. -/
theorem HighAxisData.sixth (a : HighAxisData p d k b W g l t u) (hk : 6 ≤ k) :
    18*b ≤ d := by
  linarith only [a.base.1, mul_le_mul_of_nonneg_right hk (a.pos.trans_le a.red).le]

/-- At d at least 144 the upper bound improves to 5/24. -/
theorem HighAxisData.sixth_large (a : HighAxisData p d k b W g l t u)
    (hk : 6 ≤ k) (hd : 144 ≤ d) : 96*b ≤ 5*d := by
  rcases hk.eq_or_lt with h | h
  · subst k
    have hw : W^2 ≤ 36 := by nlinarith only [a.cross_nonneg, a.cross_le]
    linarith only [a.det, hw, hd]
  · linarith only [a.base.1, hd, mul_le_mul_of_nonneg_right
      (show 7 ≤ k by omega) (a.pos.trans_le a.red).le]

/-- The two possible asymptotic slopes, before discarding the small one. -/
theorem HighAxisData.alternatives (a : HighAxisData p d k b W g l t u)
    (w : AxisWitness h d k g l t) :
    d*(h-d) ≤ 4*p*k ∨ (6 ≤ k ∧ d*(h-d) ≤ 4*p*b) := by
  have hd := a.base.2
  rcases w with hw | hw | ⟨_,hw⟩ | ⟨hk,hw⟩
  · left
    linarith only [mul_le_mul_of_nonneg_left hw hd.le, mul_pos a.prime_pos a.pos]
  · left
    have ht : t^2 ≤ d^2 := by nlinarith only [a.t_nonneg, a.t_le, hd]
    linarith only [a.first, ht, mul_le_mul_of_nonneg_left hw hd.le]
  · left
    have ht : 0 ≤ 2*d-t := by linarith only [hd, a.t_le]
    linarith only [mul_nonneg a.t_nonneg ht, a.first, mul_le_mul_of_nonneg_left hw hd.le]
  · right
    exact ⟨hk, by linarith only [a.second, a.u_le, sq_nonneg d,
      mul_le_mul_of_nonneg_left hw hd.le]⟩

theorem HighAxisData.strict (a : HighAxisData p d k b W g l t u)
    (w : AxisWitness h d k g l t) (hh : p < 4*(h-d)) :
    d < 16*k ∧ d*(h-d) ≤ 4*p*k := by
  have h₁ := mul_lt_mul_of_pos_left hh a.base.2
  rcases a.alternatives w with h₂ | ⟨hk,h₂⟩
  · refine ⟨?_,h₂⟩
    apply lt_of_mul_lt_mul_left _ a.prime_pos.le
    linarith only [h₁,h₂]
  · have he : 16*b ≤ d := by linarith only [a.sixth hk, a.pos, a.red]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left he a.prime_pos.le]

/-- The list records (k,b,W,d), with W nonnegative. -/
def highBlocks : List (ℤ × ℤ × ℤ × ℤ) :=
  [(1,1,0,4), (1,1,1,3), (1,2,0,8), (1,2,1,7), (1,3,0,12),
   (1,3,1,11), (1,4,1,15), (2,2,1,15), (2,3,0,24), (2,3,1,23),
   (2,3,2,20), (2,4,1,31), (3,3,1,35), (3,3,2,32), (3,4,1,47),
   (3,4,2,44), (3,4,3,39), (4,4,1,63), (4,4,3,55)]

theorem high_bounds (hk : 0 < k) (hr : k ≤ b) (hw : 0 ≤ W) (hwk : W ≤ k)
    (hd : d = 4*k*b-W^2) (hs : d < 16*k) :
    k ≤ 5 ∧ b ≤ 5 ∧ d < 80 := by
  have hsq : W^2 ≤ k^2 := by nlinarith only [hw, hwk, hk]
  have he : 3*k < 16 := by
    apply lt_of_mul_lt_mul_left _ hk.le
    linarith only [hd, hs, hsq, mul_le_mul_of_nonneg_left hr hk.le]
  have hb : 4*b < 16+k := by
    apply lt_of_mul_lt_mul_left _ hk.le
    linarith only [hd, hs, hsq]
  omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
private theorem high_table : ∀ i j r : Fin 6,
    let a := (i.val : ℤ)
    let c := (j.val : ℤ)
    let s := (r.val : ℤ)
    0 < a → a ≤ c → s ≤ a → 4*a*c-s^2 < 16*a →
    Nat.gcd a.natAbs (Nat.gcd c.natAbs s.natAbs) = 1 →
    (a,c,s,4*a*c-s^2) ∈ highBlocks := by decide +kernel

theorem high_enumeration (hk : 0 < k) (hr : k ≤ b) (hw : 0 ≤ W) (hwk : W ≤ k)
    (hd : d = 4*k*b-W^2) (hs : d < 16*k) (hprim : blockPrimitive k b W) :
    (k,b,W,d) ∈ highBlocks := by
  obtain ⟨hk',hb',_⟩ := high_bounds hk hr hw hwk hd hs
  have he := high_table ⟨k.toNat,by omega⟩ ⟨b.toNat,by omega⟩ ⟨W.toNat,by omega⟩
  dsimp only at he
  rw [Int.toNat_of_nonneg hk.le,Int.toNat_of_nonneg (hk.le.trans hr),
    Int.toNat_of_nonneg hw,← hd] at he
  exact he hk hr hwk hs hprim

theorem high_axis (a : HighAxisData p d k b W g l t u)
    (w : AxisWitness h d k g l t) (hh : p < 4*(h-d))
    (hprim : blockPrimitive k b W) :
    k ≤ 5 ∧ d < 16*k ∧ d < 80 ∧ (k,b,W,d) ∈ highBlocks := by
  have hs := (a.strict w hh).1
  obtain ⟨hk,_,hd⟩ := high_bounds a.pos a.red a.cross_nonneg a.cross_le a.det hs
  exact ⟨hk,hs,hd,high_enumeration a.pos a.red a.cross_nonneg a.cross_le a.det hs hprim⟩

theorem block_primitive_of_prime {P : ℕ} {c x y : ℤ} (hP : P.Prime)
    (hd : d = 4*k*b-W^2) (hd0 : 0 < d) (hsmall : d < (P : ℤ))
    (he : d*c = (P : ℤ)+k*y^2-W*x*y+b*x^2) :
    blockPrimitive k b W := by
  let r := Nat.gcd k.natAbs (Nat.gcd b.natAbs W.natAbs)
  have rk : (r : ℤ) ∣ k := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have rb : (r : ℤ) ∣ b := Int.natCast_dvd.mpr
    (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have rw' : (r : ℤ) ∣ W := Int.natCast_dvd.mpr
    (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  have rd : (r : ℤ) ∣ d := by
    rw [hd,pow_two]
    exact Int.dvd_sub (dvd_mul_of_dvd_right rb _) (dvd_mul_of_dvd_left rw' _)
  have rp : (r : ℤ) ∣ (P : ℤ) := by
    rw [show (P : ℤ) = d*c-k*y^2+W*x*y-b*x^2 by linarith only [he]]
    exact Int.dvd_sub (Int.dvd_add (Int.dvd_sub (dvd_mul_of_dvd_left rd _) (dvd_mul_of_dvd_left rk _))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left rw' _) _)) (dvd_mul_of_dvd_left rb _)
  rcases hP.eq_one_or_self_of_dvd r (Int.natCast_dvd_natCast.mp rp) with h₁ | h₂
  · exact h₁
  · rw [h₂] at rd
    exact (hsmall.not_ge (Int.le_of_dvd hd0 rd)).elim

set_option maxRecDepth 4000 in
theorem high_blocks_checked :
    highBlocks.length = 19 ∧ highBlocks.Nodup ∧
    ∀ v ∈ highBlocks,
      let a := v.1
      let c := v.2.1
      let s := v.2.2.1
      let m := v.2.2.2
      0 < a ∧ a ≤ c ∧ 0 ≤ s ∧ s ≤ a ∧ m = 4*a*c-s^2 ∧
      Nat.gcd a.natAbs (Nat.gcd c.natAbs s.natAbs) = 1 ∧ m < 16*a := by
  decide +kernel

/- A strict excess at finite p can also come from the three boundary blocks. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
private theorem quarter_table : ∀ i j r : Fin 6,
    let a := (i.val : ℤ)
    let c := (j.val : ℤ)
    let s := (r.val : ℤ)
    0 < a → a ≤ c → s ≤ a → 4*a*c-s^2 = 16*a →
    Nat.gcd a.natAbs (Nat.gcd c.natAbs s.natAbs) = 1 →
    (a,c,s,16*a) ∈ [(1,4,0,16),(3,4,0,48),(4,5,4,64)] := by decide +kernel

theorem high_finite (a : HighAxisData p d k b W g l t u)
    (w : AxisWitness h d k g l t) (hh : p < 4*h)
    (hp : 4*d^2 ≤ p) (hprim : blockPrimitive k b W) :
    (k,b,W,d) ∈ highBlocks ∨ (k,b,W,d) = (1,4,0,16) ∨
      (k,b,W,d) = (3,4,0,48) ∨ (k,b,W,d) = (4,5,4,64) := by
  have hd := a.base.2
  have ht := mul_lt_mul_of_pos_left hh hd
  have hs : d ≤ 16*k := by
    rcases a.alternatives w with h₁ | ⟨hk,h₁⟩
    · by_contra! h₂
      linarith only [ht,h₁,hp,mul_le_mul_of_nonneg_left
        (show 16*k+1 ≤ d by omega) a.prime_pos.le]
    · have he : 16*b+1 ≤ d := by linarith only [a.sixth hk,a.red,hk]
      linarith only [ht,h₁,hp,mul_le_mul_of_nonneg_left he a.prime_pos.le]
  rcases hs.lt_or_eq with hs | he
  · exact Or.inl (high_enumeration a.pos a.red a.cross_nonneg a.cross_le a.det hs hprim)
  right
  have h₁ : 3*k ≤ 16 := by
    apply le_of_mul_le_mul_left _ a.pos
    linarith only [a.base.1,he,mul_le_mul_of_nonneg_left a.red a.pos.le]
  have h₂ : 4*b ≤ 16+k := by
    apply le_of_mul_le_mul_left _ a.pos
    have hsq : W^2 ≤ k^2 := by nlinarith only [a.cross_nonneg, a.cross_le, a.pos]
    linarith only [a.det,hsq,he]
  have hw := a.cross_le
  have ht' := quarter_table ⟨k.toNat,by omega⟩ ⟨b.toNat,by omega⟩ ⟨W.toNat,by omega⟩
  dsimp only at ht'
  rw [Int.toNat_of_nonneg a.pos.le, Int.toNat_of_nonneg (a.pos.le.trans a.red),
    Int.toNat_of_nonneg a.cross_nonneg] at ht'
  rw [he]
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using
    ht' a.pos a.red a.cross_le (a.det.symm.trans he) hprim

/-- Eleven blocks whose exclusion requires a separate comparison of
other types at the same axis norm. No such exclusion is assumed in the table. -/
def comparisonKeys : List (ℤ × ℤ) :=
  [(1,3),(1,4),(1,7),(1,8),(1,11),(1,12),(2,15),(2,20),(2,24),(3,32),(3,35)]

/-- The other eight slopes in descending order, encoded by (k,d). -/
def remainingKeys : List (ℤ × ℤ) :=
  [(2,23),(3,39),(4,55),(3,44),(1,15),(2,31),(3,47),(4,63)]

set_option maxRecDepth 4000 in
private theorem high_split : ∀ v ∈ highBlocks,
    let a := v.1
    let m := v.2.2.2
    (13*a = m ↔ v = (3,4,3,39)) ∧
    ((a,m) ∈ comparisonKeys ∨ ((a,m) ∈ remainingKeys ∧
      (v = (2,3,1,23) ∨ v = (3,4,3,39) ∨ 55*a ≤ 4*m))) := by
  decide +kernel

theorem high_four_thirteenths (hv : (k,b,W,d) ∈ highBlocks) :
    13*k = d ↔ (k,b,W,d) = (3,4,3,39) :=
  (high_split _ hv).1

theorem high_remaining (hv : (k,b,W,d) ∈ highBlocks)
    (hne : (k,d) ∉ comparisonKeys) :
    (k,d) ∈ remainingKeys := ((high_split _ hv).2.resolve_left hne).1

/-- After separate exclusions, the two upper blocks are the only ones
above the 16/55 slope. The additive error d remains explicit. -/
theorem high_top_two (a : HighAxisData p d k b W g l t u)
    (w : AxisWitness h d k g l t) (hprim : blockPrimitive k b W)
    (hne : (k,d) ∉ comparisonKeys) (hs : 16*p < 55*(h-d)) :
    (k,b,W,d) = (2,3,1,23) ∨ (k,b,W,d) = (3,4,3,39) := by
  have hh : p < 4*(h-d) := by linarith only [hs, a.prime_pos]
  obtain ⟨_,_,_,hv⟩ := high_axis a w hh hprim
  have ht : (k,b,W,d) = (2,3,1,23) ∨ (k,b,W,d) = (3,4,3,39) ∨ 55*k ≤ 4*d :=
    ((high_split _ hv).2.resolve_left hne).2
  rcases ht with h₁ | h₁ | h₁
  · exact Or.inl h₁
  · exact Or.inr h₁
  · linarith only [(a.strict w hh).2, mul_lt_mul_of_pos_left hs a.base.2,
      mul_le_mul_of_nonneg_left h₁ a.prime_pos.le]

/-- Link the normalized table to the real-valued slopes in SlopeCutoff.
The sign of the off-diagonal coefficient has no effect. -/
theorem SlopeData.above_quarter {j : ℤ} (a : SlopeData d k b W j)
    (hx : (1:ℝ)/4 < 4*(j:ℝ)/d) (hprim : blockPrimitive k b |W|) :
    j = k ∧ k ≤ 5 ∧ d < 16*k ∧ d < 80 ∧ (k,b,|W|,d) ∈ highBlocks := by
  have ht : (d : ℝ) < 16*j := by linarith only [(lt_div_iff₀ a.den_pos).mp hx]
  have hs : d < 16*j := by exact_mod_cast ht
  have hw : |W| ≤ k := by simpa [abs_of_pos a.pos] using sq_le_sq.mp a.cross
  have he : j = k := by
    rcases a.branch with h₁ | ⟨hk,rfl⟩
    · exact h₁
    have hb := a.pos.trans_le a.red
    linarith only [a.det, a.cross, hs, hb,
      mul_le_mul_of_nonneg_right hk hb.le,
      mul_le_mul_of_nonneg_left a.red a.pos.le]
  have hd : d = 4*k*b-|W|^2 := by rw [sq_abs, a.det]
  rw [he] at hs
  obtain ⟨hk,_,hm⟩ := high_bounds a.pos a.red (abs_nonneg W) hw hd hs
  exact ⟨he,hk,hs,hm,high_enumeration a.pos a.red (abs_nonneg W) hw hd hs hprim⟩

end GrossCrossings.Directional
