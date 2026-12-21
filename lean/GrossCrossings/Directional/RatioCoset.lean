import GrossCrossings.Directional.LongAxis
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.IntervalCases

/-!
# Comparing the shortest representatives of q and 5q modulo 12

Five exchanges the two classes, and every unit modulo 12 is ±1 or ±5.
The former fact gives both sharp bounds. The latter forces **every**
minimizer on the shorter side to be primitive, including in a tie.
-/

namespace GrossCrossings.Directional.RatioCoset

abbrev Vec := ℤ × ℤ

def Same (u q : Vec) : Prop :=
  u.1 ≡ q.1 [ZMOD 12] ∧ u.2 ≡ q.2 [ZMOD 12]

def OrderTwelve (q : Vec) : Prop :=
  ∀ k : ℤ, Same (k • q) 0 → 12 ∣ k

def H (a b c : ℤ) (u : Vec) := binaryNorm a b c u.1 u.2

def Shortest (a b c : ℤ) (q u : Vec) : Prop :=
  Same u q ∧ ∀ w, Same w q → H a b c u ≤ H a b c w

variable {q u v w : Vec} {a b c d : ℤ}

theorem Same.symm (h : Same u v) : Same v u := ⟨h.1.symm, h.2.symm⟩

theorem Same.trans (h : Same u v) (h' : Same v w) : Same u w :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem Same.smul (h : Same u v) (k : ℤ) : Same (k • u) (k • v) :=
  ⟨h.1.mul_left k, h.2.mul_left k⟩

private theorem same_scalar {i j : ℤ} (h : i ≡ j [ZMOD 12]) (u : Vec) :
    Same (i • u) (j • u) := ⟨h.mul_right _, h.mul_right _⟩

theorem H_smul (a b c k : ℤ) (u : Vec) :
    H a b c (k • u) = k^2 * H a b c u := by
  change binaryNorm a b c (k*u.1) (k*u.2) = _
  unfold H binaryNorm
  ring

theorem H_pos (ha : 0 < a) (hd : b^2 < a*c) (hu : u ≠ 0) :
    0 < H a b c u := by
  have e : a * H a b c u = (a*u.1+b*u.2)^2 + (a*c-b^2)*u.2^2 := by
    unfold H binaryNorm
    ring
  apply pos_of_mul_pos_right _ ha.le
  rw [e]
  by_cases hy : u.2 = 0
  · have hx : u.1 ≠ 0 := fun h => hu (Prod.ext h hy)
    simpa [hy] using sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hd)
      (sq_pos_of_ne_zero hy))

theorem exists_shortest (ha : 0 < a) (hd : b^2 < a*c) (q : Vec) :
    ∃ u, Shortest a b c q u := by
  classical
  have hn (w : Vec) : 0 ≤ H a b c w := by
    by_cases hw : w = 0
    · simp [hw, H, binaryNorm]
    · exact (H_pos ha hd hw).le
  let P (n : ℕ) := ∃ w, Same w q ∧ H a b c w = n
  have ex : ∃ n, P n :=
    ⟨(H a b c q).toNat,q,⟨rfl,rfl⟩,(Int.toNat_of_nonneg (hn q)).symm⟩
  obtain ⟨u,hu,he⟩ := Nat.find_spec ex
  refine ⟨u,hu,?_⟩
  intro w hw
  have e := Int.toNat_of_nonneg (hn w)
  have h : Nat.find ex ≤ (H a b c w).toNat := Nat.find_min' ex ⟨w,hw,e.symm⟩
  omega

private theorem five_twice (q : Vec) : Same ((5:ℤ) • (5:ℤ) • q) q := by
  rw [smul_smul]
  simpa only [one_smul] using same_scalar (show (5:ℤ)*5 ≡ 1 [ZMOD 12] by decide) q

private theorem compare (hv : Shortest a b c q v) (h : Same ((5:ℤ) • u) q) :
    H a b c v ≤ 25 * H a b c u ∧
    (H a b c v = 25 * H a b c u ↔ Shortest a b c q ((5:ℤ) • u)) := by
  have e : H a b c ((5:ℤ) • u) = 25 * H a b c u := H_smul a b c 5 u
  rw [← e]
  have hle := hv.2 _ h
  exact ⟨hle, fun he => ⟨h,fun w hw => he.ge.trans (hv.2 w hw)⟩,
    fun hs => le_antisymm hle (hs.2 v hv.1)⟩

/-- Equality means that the fivefold multiple is also shortest.
It need not be the chosen representative of the opposite class. -/
theorem bounds (hu : Shortest a b c q u) (hv : Shortest a b c ((5:ℤ) • q) v) :
    H a b c v ≤ 25 * H a b c u ∧ H a b c u ≤ 25 * H a b c v ∧
    (H a b c v = 25 * H a b c u ↔ Shortest a b c ((5:ℤ) • q) ((5:ℤ) • u)) ∧
    (H a b c u = 25 * H a b c v ↔ Shortest a b c q ((5:ℤ) • v)) := by
  obtain ⟨hl,el⟩ := compare hv (hu.1.smul 5)
  obtain ⟨hr,er⟩ := compare hu ((hv.1.smul 5).trans (five_twice q))
  exact ⟨hl,hr,el,er⟩

/-- A common factor of a lift is a unit modulo 12, even when neither
coordinate of the marking is a unit. -/
theorem unit_factor (hq : OrderTwelve q) (h : Same (d • w) q) :
    d ≡ 1 [ZMOD 12] ∨ d ≡ -1 [ZMOD 12] ∨
    5*d ≡ 1 [ZMOD 12] ∨ 5*d ≡ -1 [ZMOD 12] := by
  have cancel (k : ℤ) (hk : 12 ∣ k*d) : 12 ∣ k := by
    apply hq
    have e := h.symm.smul k
    rw [smul_smul] at e
    have hz : k*d ≡ 0 [ZMOD 12] := by rw [Int.modEq_iff_dvd]; omega
    exact e.trans (by simpa only [zero_smul] using same_scalar hz w)
  have h₄ : ¬12 ∣ 4*d := fun hd => (by decide : ¬(12:ℤ) ∣ 4) (cancel 4 hd)
  have h₆ : ¬12 ∣ 6*d := fun hd => (by decide : ¬(12:ℤ) ∣ 6) (cancel 6 hd)
  have hr : d ≡ d % 12 [ZMOD 12] := by unfold Int.ModEq; omega
  have cases (r : ℤ) (lo : 0 ≤ r) (hi : r < 12) :
      4*r ≡ 0 [ZMOD 12] ∨ 6*r ≡ 0 [ZMOD 12] ∨
      r ≡ 1 [ZMOD 12] ∨ r ≡ -1 [ZMOD 12] ∨
      5*r ≡ 1 [ZMOD 12] ∨ 5*r ≡ -1 [ZMOD 12] := by
    interval_cases r <;> decide
  rcases cases (d % 12) (by omega) (by omega) with e | e | e | e | e | e
  · exact (h₄ (by have := Int.modEq_iff_dvd.mp ((hr.mul_left 4).trans e); omega)).elim
  · exact (h₆ (by have := Int.modEq_iff_dvd.mp ((hr.mul_left 6).trans e); omega)).elim
  · exact Or.inl (hr.trans e)
  · exact Or.inr (Or.inl (hr.trans e))
  · exact Or.inr (Or.inr (Or.inl ((hr.mul_left 5).trans e)))
  · exact Or.inr (Or.inr (Or.inr ((hr.mul_left 5).trans e)))

private theorem divide (h : Same (d • w) q) {t i : ℤ} (hi : t*d ≡ i [ZMOD 12]) :
    Same (i • w) (t • q) := by
  have ht := h.smul t
  rw [smul_smul] at ht
  exact (same_scalar hi w).symm.trans ht

/-- This also covers ties. Only the smaller of the two minima is needed
to exclude all proper divisors of its representatives. -/
theorem primitive (ha : 0 < a) (hd : b^2 < a*c) (hq : OrderTwelve q)
    (hu : Shortest a b c q u) (hv : Shortest a b c ((5:ℤ) • q) v)
    (hle : H a b c u ≤ H a b c v) : Int.gcd u.1 u.2 = 1 := by
  let g : ℤ := Int.gcd u.1 u.2
  obtain ⟨x,hx⟩ : g ∣ u.1 := Int.gcd_dvd_left _ _
  obtain ⟨y,hy⟩ : g ∣ u.2 := Int.gcd_dvd_right _ _
  let w : Vec := (x,y)
  have e : u = g • w := Prod.ext hx hy
  have h : Same (g • w) q := e ▸ hu.1
  have hmin : H a b c u ≤ H a b c w := by
    rcases unit_factor hq h with h₁ | h₂ | h₃ | h₄
    · have hw := divide h (t := 1) (i := 1) (by rwa [one_mul])
      exact hu.2 w (by simpa only [one_smul] using hw)
    · have hw : Same ((-1:ℤ) • w) q := by
        simpa only [one_smul] using divide h (t := 1) (i := -1) (by rwa [one_mul])
      simpa only [H_smul, neg_sq, one_pow, one_mul] using hu.2 _ hw
    · exact hle.trans (hv.2 w (by simpa only [one_smul] using divide h (t := 5) h₃))
    · simpa only [H_smul, neg_sq, one_pow, one_mul] using
        hle.trans (hv.2 _ (divide h (t := 5) h₄))
  have hw : w ≠ 0 := by
    intro hw
    rw [hw,smul_zero] at h
    exact (by decide : ¬(12:ℤ) ∣ 1) (hq 1 (by rw [one_smul]; exact h.symm))
  rw [e,H_smul] at hmin
  have hg : g^2 ≤ 1 := le_of_mul_le_mul_right
    (hmin.trans_eq (one_mul _).symm) (H_pos ha hd hw)
  have hn : g ≠ 0 := by
    intro hn
    rw [hn,zero_smul] at h
    exact (by decide : ¬(12:ℤ) ∣ 1) (hq 1 (by rw [one_smul]; exact h.symm))
  have hg' : g = 1 := by
    have : 0 ≤ g := Int.natCast_nonneg _
    nlinarith [show 1 ≤ g by omega]
  unfold g at hg'
  exact_mod_cast hg'

theorem OrderTwelve.five (hq : OrderTwelve q) : OrderTwelve ((5:ℤ) • q) := by
  intro k hk
  have h := hk.smul 5
  rw [smul_zero,smul_comm (5:ℤ) k] at h
  exact hq k (((five_twice q).smul k).symm.trans h)

theorem primitive_mate (ha : 0 < a) (hd : b^2 < a*c) (hq : OrderTwelve q)
    (hu : Shortest a b c q u) (hv : Shortest a b c ((5:ℤ) • q) v)
    (hle : H a b c v ≤ H a b c u) : Int.gcd v.1 v.2 = 1 :=
  primitive ha hd hq.five hv ⟨hu.1.trans (five_twice q).symm,
    fun w hw => hu.2 w (hw.trans (five_twice q))⟩ hle

section LongAxis

open LongAxis

variable {p B W U V C y z i j : ℤ}

/-- The column obstruction excludes orders dividing 4 and orders dividing 6.
These cover all proper divisors of 12. -/
theorem column_order (hpr : Prime p) (hbig : 3 < p) (hd : d = 24*B-W^2)
    (hp : d*C = p+6*U^2-W*U*V+B*V^2) : OrderTwelve (V,W) := by
  have hc := column_obstruction hpr hbig hd hp
  intro k hk
  have step (t r : ℤ) (h : t*k ≡ r [ZMOD 12]) : Same (r • (V,W)) 0 := by
    have e := hk.smul t
    rw [smul_smul,smul_zero] at e
    exact (same_scalar h (V,W)).symm.trans e
  have h₄ (t : ℤ) (h : t*k ≡ 4 [ZMOD 12]) : False := by
    have e := step t 4 h
    change 4*V ≡ 0 [ZMOD 12] ∧ 4*W ≡ 0 [ZMOD 12] at e
    rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd] at e
    exact hc (Or.inl (by constructor <;> omega))
  have h₆ (t : ℤ) (h : t*k ≡ 6 [ZMOD 12]) : False := by
    have e := step t 6 h
    change 6*V ≡ 0 [ZMOD 12] ∧ 6*W ≡ 0 [ZMOD 12] at e
    rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd] at e
    exact hc (Or.inr (by constructor <;> omega))
  have hr : k ≡ k % 12 [ZMOD 12] := by unfold Int.ModEq; omega
  have cases (r : ℤ) (lo : 0 ≤ r) (hi : r < 12) :
      r ≡ 0 [ZMOD 12] ∨ 1*r ≡ 4 [ZMOD 12] ∨ -1*r ≡ 4 [ZMOD 12] ∨
      3*r ≡ 6 [ZMOD 12] ∨ 6*r ≡ 6 [ZMOD 12] := by
    interval_cases r <;> decide
  rcases cases (k % 12) (by omega) (by omega) with e | e | e | e | e
  · have := Int.modEq_iff_dvd.mp (hr.trans e)
    omega
  · exact (h₄ 1 ((hr.mul_left 1).trans e)).elim
  · exact (h₄ (-1) ((hr.mul_left (-1)).trans e)).elim
  · exact (h₆ 3 ((hr.mul_left 3).trans e)).elim
  · exact (h₆ 6 ((hr.mul_left 6).trans e)).elim

/-- The common binary form uses coordinates in the order (z,y),
as in LongAxis.plane. -/
def offset (q : Vec) (y z : ℤ) : Vec := (q.1-12*z,q.2-12*y)

theorem same_iff_offset : Same w q ↔ ∃ y z : ℤ, w = offset q y z := by
  simp only [Same,Int.modEq_iff_dvd]
  constructor
  · rintro ⟨⟨z,hz⟩,⟨y,hy⟩⟩
    exact ⟨y,z,Prod.ext (by change w.1 = q.1-12*z; omega) (by change w.2 = q.2-12*y; omega)⟩
  · rintro ⟨y,z,rfl⟩
    simp only [offset]
    constructor <;> omega

def MinAtOne (M : Mat) (y z : ℤ) : Prop :=
  ∀ i j, norm M 1 y z ≤ norm M 1 i j

/-- The excess above the common plane threshold, multiplied by six. -/
def excess (p : ℤ) (M : Mat) (y z : ℤ) : ℤ := 6*norm M 1 y z - p

theorem at_one_iff {M : Mat}
    (he : ∀ i j, 24 * excess p M i j = H a b c (offset q i j)) :
    MinAtOne M y z ↔ Shortest a b c q (offset q y z) := by
  constructor
  · intro h
    refine ⟨same_iff_offset.mpr ⟨y,z,rfl⟩,?_⟩
    intro w hw
    obtain ⟨i,j,rfl⟩ := same_iff_offset.mp hw
    rw [← he,← he]
    unfold excess
    have := h i j
    omega
  · intro h i j
    have e := h.2 _ (same_iff_offset.mpr ⟨i,j,rfl⟩)
    rw [← he,← he] at e
    unfold excess at e
    omega

/-- Exact completion at height one for both gluings, without a choice of
a reduced basis or a unit coordinate. -/
theorem heights (hd : d = 24*B-W^2) (hp : d*C = p+6*U^2-W*U*V+B*V^2)
    (y z : ℤ) :
    24 * excess p (base B W U V C) y z =
      H d (W*V-12*U) (24*C-V^2) (offset (V,W) y z) ∧
    24 * excess p (mate B W U V C) y z =
      H d (W*V-12*U) (24*C-V^2) (offset ((5:ℤ) • (V,W)) y z) := by
  rw [show p = d*C-6*U^2+W*U*V-B*V^2 by linarith only [hp],hd]
  change _ ∧ _ = H _ _ _ (offset (5*V,5*W) y z)
  simp only [excess,norm,Glue.value,mate,base,Matrix.adjugate_fin_three,Matrix.cons_val,
    Matrix.of_apply,H,offset,binaryNorm]
  constructor <;> ring

/-- Both height-one minima are attained without any size condition on d
relative to p. This does not assert minimality among all nonzero heights. -/
theorem height_minima (hd₀ : 0 < d) (hp₀ : 0 < p)
    (hd : d = 24*B-W^2) (hp : d*C = p+6*U^2-W*U*V+B*V^2) :
    (∃ y z, MinAtOne (base B W U V C) y z) ∧
    (∃ i j, MinAtOne (mate B W U V C) i j) := by
  have det := (LongAxis.completions hd hp).2.2
  have hpos : (W*V-12*U)^2 < d*(24*C-V^2) := by linarith only [det,hp₀]
  constructor
  · obtain ⟨u,hu⟩ := exists_shortest hd₀ hpos (V,W)
    obtain ⟨y,z,rfl⟩ := same_iff_offset.mp hu.1
    exact ⟨y,z,(at_one_iff fun i j => (heights hd hp i j).1).mpr hu⟩
  · obtain ⟨v,hv⟩ := exists_shortest hd₀ hpos ((5:ℤ) • (V,W))
    obtain ⟨i,j,rfl⟩ := same_iff_offset.mp hv.1
    exact ⟨i,j,(at_one_iff fun y z => (heights hd hp y z).2).mpr hv⟩

/-- In the reverse direction the lift of 25q must be translated back to q.
The equality tests concern *some* minimizer, allowing ties on either side. -/
theorem height_bounds (hd : d = 24*B-W^2) (hp : d*C = p+6*U^2-W*U*V+B*V^2)
    (h₁ : MinAtOne (base B W U V C) y z) (h₅ : MinAtOne (mate B W U V C) i j) :
    excess p (mate B W U V C) i j ≤ 25 * excess p (base B W U V C) y z ∧
    excess p (base B W U V C) y z ≤ 25 * excess p (mate B W U V C) i j ∧
    (excess p (mate B W U V C) i j = 25 * excess p (base B W U V C) y z ↔
      MinAtOne (mate B W U V C) (5*y) (5*z)) ∧
    (excess p (base B W U V C) y z = 25 * excess p (mate B W U V C) i j ↔
      MinAtOne (base B W U V C) (5*i-2*W) (5*j-2*V)) := by
  have e₁ := fun y z => (heights hd hp y z).1
  have e₅ := fun i j => (heights hd hp i j).2
  have h := bounds ((at_one_iff e₁).mp h₁) ((at_one_iff e₅).mp h₅)
  have left : (5:ℤ) • offset (V,W) y z = offset ((5:ℤ) • (V,W)) (5*y) (5*z) := by
    change (5*(V-12*z),5*(W-12*y)) = (5*V-12*(5*z),5*W-12*(5*y))
    apply Prod.ext <;> dsimp <;> ring
  have right : (5:ℤ) • offset ((5:ℤ) • (V,W)) i j =
      offset (V,W) (5*i-2*W) (5*j-2*V) := by
    change (5*(5*V-12*j),5*(5*W-12*i)) = (V-12*(5*j-2*V),W-12*(5*i-2*W))
    apply Prod.ext <;> dsimp <;> ring
  rw [← e₁,← e₅,left,right,← at_one_iff e₅,← at_one_iff e₁] at h
  obtain ⟨hl,hr,el,er⟩ := h
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [← el]; omega
  · rw [← er]; omega

/-- An actual height-one minimizer on the shorter side has primitive offset. -/
theorem offset_primitive (hpr : Prime p) (hbig : 3 < p) (hd₀ : 0 < d)
    (hd : d = 24*B-W^2) (hp : d*C = p+6*U^2-W*U*V+B*V^2)
    (h₁ : MinAtOne (base B W U V C) y z) (h₅ : MinAtOne (mate B W U V C) i j)
    (hle : norm (base B W U V C) 1 y z ≤ norm (mate B W U V C) 1 i j) :
    Int.gcd (V-12*z) (W-12*y) = 1 := by
  have e₁ := fun y z => (heights hd hp y z).1
  have e₅ := fun i j => (heights hd hp i j).2
  have det := (LongAxis.completions hd hp).2.2
  have hpos : (W*V-12*U)^2 < d*(24*C-V^2) := by linarith only [det,hbig]
  refine primitive hd₀ hpos (column_order hpr hbig hd hp)
    ((at_one_iff e₁).mp h₁) ((at_one_iff e₅).mp h₅) ?_
  rw [← e₁,← e₅]
  unfold excess
  omega

end LongAxis

end GrossCrossings.Directional.RatioCoset
