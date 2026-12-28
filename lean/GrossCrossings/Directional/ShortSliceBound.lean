import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting separated points by parallel determinant slices

A vector v of sup norm L defines the slices. We keep the longer coordinate
of v as our axis along each slice. No assumption that v belongs to the
finite set or that the origin is excluded is required.
-/
namespace GrossCrossings.Directional.ShortSliceBound
open Finset

abbrev Point := ℤ × ℤ

def det (v x : Point) : ℤ := v.1 * x.2 - v.2 * x.1
def supNorm (x : Point) : ℤ := max |x.1| |x.2|
def axis (v x : Point) : ℤ := if |v.2| ≤ |v.1| then x.1 else x.2
def label (v : Point) (L U r : ℤ) (x : Point) : Point :=
  (det v x / r, (axis v x + U) / L)

variable {x y v : Point} {L U r : ℤ}

theorem det_bound (hv : supNorm v = L) (hx : supNorm x ≤ U) :
    |det v x| ≤ 2 * L * U := by
  obtain ⟨ha,hb⟩ := max_le_iff.mp (show max |v.1| |v.2| ≤ L from hv.le)
  obtain ⟨hu,hw⟩ := max_le_iff.mp hx
  have hL := (abs_nonneg _).trans ha
  calc
    _ ≤ |v.1 * x.2| + |v.2 * x.1| := abs_sub _ _
    _ = |v.1| * |x.2| + |v.2| * |x.1| := by rw [abs_mul,abs_mul]
    _ ≤ L * U + L * U := add_le_add (mul_le_mul ha hw (abs_nonneg _) hL)
      (mul_le_mul hb hu (abs_nonneg _) hL)
    _ = _ := by ring

/-- Projection to the longer axis is an isometry on every determinant slice. -/
theorem same_slice (hL : 0 < L) (hv : supNorm v = L) (he : det v x = det v y) :
    supNorm (x-y) = |axis v x - axis v y| := by
  have h : v.1 * (x.2-y.2) = v.2 * (x.1-y.1) := by
    unfold det at he
    linarith only [he]
  have h' := congrArg abs h
  rw [abs_mul,abs_mul] at h'
  change max |x.1-y.1| |x.2-y.2| = _
  unfold axis
  by_cases hm : |v.2| ≤ |v.1|
  · rw [if_pos hm,if_pos hm,max_eq_left]
    have ha : 0 < |v.1| := by simpa [← hv,supNorm,max_eq_left hm] using hL
    apply le_of_mul_le_mul_left _ ha
    rw [h']
    exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
  rw [if_neg hm,if_neg hm,max_eq_right]
  have hb := le_of_not_ge hm
  have ha : 0 < |v.2| := by simpa [← hv,supNorm,max_eq_right hb] using hL
  apply le_of_mul_le_mul_left _ ha
  rw [← h']
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

private theorem bucket {a b : ℤ} (hL : 0 < L) (h : (a+U)/L = (b+U)/L) :
    |a-b| < L := by
  have h₁ := Int.emod_add_mul_ediv (a+U) L
  have h₂ := Int.emod_add_mul_ediv (b+U) L
  rw [h] at h₁
  have ha := Int.emod_nonneg (a+U) hL.ne'
  have hb := Int.emod_nonneg (b+U) hL.ne'
  have ha' := Int.emod_lt_of_pos (a+U) hL
  have hb' := Int.emod_lt_of_pos (b+U) hL
  rw [abs_lt]
  omega

theorem label_mem (hL : 0 < L) (hr : 0 < r) (hv : supNorm v = L)
    (hx : supNorm x ≤ U) (hd : r ∣ det v x) :
    label v L U r x ∈ Icc (-(2*L*U/r)) (2*L*U/r) ×ˢ Icc 0 (2*U/L) := by
  have he : |det v x / r| ≤ 2*L*U/r := by
    apply (Int.le_ediv_iff_mul_le hr).mpr
    calc
      _ = |r * (det v x / r)| := by rw [abs_mul,abs_of_pos hr,mul_comm]
      _ ≤ _ := by rw [Int.mul_ediv_cancel' hd]; exact det_bound hv hx
  have hax : |axis v x| ≤ U := by
    unfold axis
    split
    · exact (max_le_iff.mp hx).1
    exact (max_le_iff.mp hx).2
  obtain ⟨ha,hb⟩ := abs_le.mp hax
  exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp he),mem_Icc.mpr
    ⟨Int.ediv_nonneg (by omega) hL.le,Int.ediv_le_ediv (by omega) (by omega)⟩⟩

variable {V : Finset Point}

/-- The determinant label controls the direction transverse to v.
A length-L bucket on the longer axis then distinguishes points. -/
theorem injective (hL : 0 < L) (hv : supNorm v = L)
    (hd : ∀ x ∈ V, r ∣ det v x)
    (hs : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → L ≤ supNorm (x-y)) (U : ℤ) :
    Set.InjOn (label v L U r) V := by
  intro x hx y hy he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have hdet : det v x = det v y := by
    calc
      _ = r * (det v x / r) := (Int.mul_ediv_cancel' (hd x hx)).symm
      _ = _ := by rw [h₁,Int.mul_ediv_cancel' (hd y hy)]
  by_contra hne
  have h := hs x hx y hy hne
  rw [same_slice hL hv hdet] at h
  exact h.not_gt (bucket hL h₂)

/-- Exact bound, with integer division and both endpoints included. -/
theorem card_int (hL : 0 < L) (hU : 0 ≤ U) (hr : 0 < r) (hv : supNorm v = L)
    (hb : ∀ x ∈ V, supNorm x ≤ U)
    (hd : ∀ x ∈ V, r ∣ det v x)
    (hs : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → L ≤ supNorm (x-y)) :
    (V.card : ℤ) ≤ (2*(2*L*U/r)+1) * (2*U/L+1) := by
  let q := 2*L*U/r
  let m := 2*U/L
  have hq : 0 ≤ q := Int.ediv_nonneg (mul_nonneg (by omega) hU) hr.le
  have hm : 0 ≤ m := Int.ediv_nonneg (by omega) hL.le
  have ht : Set.MapsTo (label v L U r) V (Icc (-q) q ×ˢ Icc 0 m : Finset _) :=
    fun x hx => label_mem hL hr hv (hb x hx) (hd x hx)
  have hcard := card_le_card_of_injOn _ ht (injective hL hv hd hs U)
  have he : (V.card : ℤ) ≤ ((Icc (-q) q ×ˢ Icc 0 m : Finset _).card : ℤ) := by
    exact_mod_cast hcard
  rw [card_product,Nat.cast_mul,Int.card_Icc_of_le (-q) q (by omega),
    Int.card_Icc_of_le 0 m (by omega),sub_zero,show q + 1 - -q = 2*q + 1 by omega] at he
  exact he

/-- A real side parameter is allowed. The two terms record the area
contribution and the contribution along a single short direction. -/
theorem card_real {B : ℝ} (hL : 0 < L) (hB : (L : ℝ) ≤ B) (hr : 0 < r)
    (hv : supNorm v = L) (hb : ∀ x ∈ V, (supNorm x : ℝ) ≤ B)
    (hd : ∀ x ∈ V, r ∣ det v x)
    (hs : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → L ≤ supNorm (x-y)) :
    (V.card : ℝ) ≤ 12 * B^2 / r + 3 * B / L := by
  let U : ℤ := ⌊B⌋
  let q := 2*L*U/r
  let m := 2*U/L
  have hlu : L ≤ U := Int.le_floor.mpr hB
  have hu : 0 ≤ U := hL.le.trans hlu
  have hU : (U : ℝ) ≤ B := Int.floor_le B
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hint := card_int hL hu hr hv (fun x hx => Int.le_floor.mpr (hb x hx)) hd hs
  change (V.card : ℤ) ≤ (2*q+1)*(m+1) at hint
  have hc : (V.card : ℝ) ≤ (2*(q:ℝ)+1)*((m:ℝ)+1) := by exact_mod_cast hint
  have hq : q * r ≤ 2*L*U := (Int.le_ediv_iff_mul_le hr).mp le_rfl
  have hm : m * L ≤ 2*U := (Int.le_ediv_iff_mul_le hL).mp le_rfl
  have hqr : (q:ℝ) * r ≤ 2*(L:ℝ)*U := by exact_mod_cast hq
  have hmr : (m:ℝ) * L ≤ 2*(U:ℝ) := by exact_mod_cast hm
  have hq' : 2*(q:ℝ)+1 ≤ 4*(L:ℝ)*B/r + 1 := by
    apply add_le_add_left
    apply (le_div_iff₀ hr').mpr
    linarith only [hqr,mul_le_mul_of_nonneg_left hU hL'.le]
  have hm' : (m:ℝ)+1 ≤ 3*B/L := by
    apply (le_div_iff₀ hL').mpr
    linarith only [hmr,hU,hB]
  have hm0 : (0:ℝ) ≤ m := by
    exact_mod_cast (show 0 ≤ m from Int.ediv_nonneg (by omega) hL.le)
  have hB0 := hL'.trans_le hB
  refine hc.trans ((mul_le_mul hq' hm' (by linarith only [hm0]) (by positivity)).trans ?_)
  apply le_of_eq
  field_simp
  ring

/-- An integer side parameter without explicit casts in the hypotheses. -/
theorem card (hL : 0 < L) (hU : L ≤ U) (hr : 0 < r) (hv : supNorm v = L)
    (hb : ∀ x ∈ V, supNorm x ≤ U)
    (hd : ∀ x ∈ V, r ∣ det v x)
    (hs : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → L ≤ supNorm (x-y)) :
    (V.card : ℝ) ≤ 12 * (U:ℝ)^2 / r + 3 * (U:ℝ) / L :=
  card_real hL (by exact_mod_cast hU) hr hv
    (fun x hx => by exact_mod_cast hb x hx) hd hs

end GrossCrossings.Directional.ShortSliceBound
