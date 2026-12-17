import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-frequency collisions in a short-interval character moment

The bound below counts (u,u') over the whole block at once. It only
requires the second fixed frequency to be a unit. It does not require
g to be odd, nor the two varying integers to be units.
-/

open Finset

namespace GrossCrossings.Directional.HighCollision
noncomputable section

/-- The gcd is positive because the modulus is positive. -/
def step (g r s : ℤ) : ℤ := Int.gcd g (r ^ 2 - s ^ 2)

theorem step_facts {g : ℤ} (hg : 0 < g) (r s : ℤ) :
    0 < step g r s ∧ step g r s ∣ g ∧
    0 < g / step g r s ∧ step g r s * (g / step g r s) = g := by
  have ha : 0 < step g r s := by
    unfold step
    have h := Int.gcd_pos_of_ne_zero_left (r ^ 2 - s ^ 2) hg.ne'
    omega
  have hd : step g r s ∣ g := Int.gcd_dvd_left _ _
  have hmul := Int.mul_ediv_cancel' hd
  exact ⟨ha, hd, pos_of_mul_pos_right (hmul.symm ▸ hg) ha.le, hmul⟩

theorem shift_dvd {g r s u v : ℤ} (hs : IsCoprime g s)
    (hc : u * r ^ 2 ≡ v * s ^ 2 [ZMOD g]) :
    step g r s ∣ v - u := by
  have h₁ : step g r s ∣ g := Int.gcd_dvd_left _ _
  have h₂ : step g r s ∣ r ^ 2 - s ^ 2 := Int.gcd_dvd_right _ _
  have h₃ : IsCoprime (step g r s) (s ^ 2) :=
    (hs.of_isCoprime_of_dvd_left h₁).pow_right
  apply h₃.dvd_of_dvd_mul_right
  rw [show (v - u) * s ^ 2 = (v * s ^ 2 - u * r ^ 2) + u * (r ^ 2 - s ^ 2) by ring]
  exact dvd_add (h₁.trans (Int.modEq_iff_dvd.mp hc)) (dvd_mul_of_dvd_right h₂ _)

theorem one_class {g r s u v w z : ℤ} (hg : 0 < g)
    (h₁ : u * r ^ 2 ≡ v * s ^ 2 [ZMOD g])
    (h₂ : w * r ^ 2 ≡ z * s ^ 2 [ZMOD g]) (hd : v - u = z - w) :
    u ≡ w [ZMOD g / step g r s] := by
  apply Int.ModEq.cancel_right_div_gcd (c := r ^ 2 - s ^ 2) hg
  have hz : z = v - u + w := by omega
  rw [hz] at h₂
  rw [mul_sub, mul_sub w]
  refine (h₁.sub_right (u * s ^ 2)).trans ?_
  rw [show v * s ^ 2 - u * s ^ 2 = (v - u + w) * s ^ 2 - w * s ^ 2 by ring]
  exact (h₂.sub_right (w * s ^ 2)).symm

private def bucket (A : ℝ) (d u : ℤ) : ℤ := ⌊((u : ℝ) - A) / (d : ℝ)⌋
private def bins (W : ℝ) (d : ℤ) : Finset ℤ := Icc 0 ⌊W / (d : ℝ)⌋

private theorem bucket_mem {A W : ℝ} {d u : ℤ} (hd : 0 < d)
    (hl : A ≤ (u : ℝ)) (hu : (u : ℝ) ≤ A + W) :
    bucket A d u ∈ bins W d := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  exact mem_Icc.mpr ⟨Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr hl) hd'.le),
    Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hd'.le)⟩

private theorem bucket_unique {A : ℝ} {d u v : ℤ} (hd : 0 < d)
    (he : bucket A d u = bucket A d v) (hm : u ≡ v [ZMOD d]) : u = v := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hm
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have h' : (v : ℝ) - u = (d : ℝ) * k := by exact_mod_cast hk
  have ht : ((v : ℝ) - A) / d = ((u : ℝ) - A) / d + k := by
    field_simp
    linarith
  unfold bucket at he
  rw [ht, Int.floor_add_intCast] at he
  have hk₀ : k = 0 := by omega
  rw [hk₀, mul_zero] at hk
  omega

private theorem bins_bound {W : ℝ} {d : ℤ} (hd : 0 < d) (hW : 0 ≤ W) :
    ((bins W d).card : ℝ) * d ≤ W + d := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hq := Int.floor_nonneg.mpr (div_nonneg hW hd'.le)
  have hcard : ((bins W d).card : ℤ) = ⌊W / (d : ℝ)⌋ + 1 := by
    unfold bins
    rw [Int.card_Icc_of_le 0 ⌊W / (d : ℝ)⌋ (by omega), sub_zero]
  have hh : ((bins W d).card : ℝ) = (⌊W / (d : ℝ)⌋ : ℝ) + 1 := by exact_mod_cast hcard
  rw [hh, add_mul, one_mul]
  exact add_le_add_left ((le_div_iff₀ hd').mp (Int.floor_le _)) _

/-- A shift is encoded by a bucket of size a; for a fixed shift,
the first coordinate is encoded by a bucket of size g/a. -/
private def encode (A X : ℝ) (a d : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (bucket (-X) a (z.2 - z.1), bucket A d z.1)

theorem count_exact {g r s : ℤ} (hg : 0 < g) (hs : IsCoprime g s)
    {A U X : ℝ} (hU : 0 ≤ U) (hX : 0 ≤ X) (S : Finset (ℤ × ℤ))
    (hS : ∀ z ∈ S, A ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ A + U ∧
      |(z.2 : ℝ) - z.1| ≤ X ∧ z.1 * r ^ 2 ≡ z.2 * s ^ 2 [ZMOD g]) :
    (S.card : ℝ) * g ≤ (2 * X + step g r s) * (U + ((g / step g r s : ℤ) : ℝ)) := by
  let a := step g r s
  let d := g / a
  obtain ⟨ha, _, hd, hm⟩ := step_facts hg r s
  have hcard : S.card ≤ ((bins (2 * X) a) ×ˢ (bins U d)).card := by
    apply card_le_card_of_injOn (encode A X a d)
    · intro z hz
      obtain ⟨hl, hu, hx, _⟩ := hS z hz
      obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
      exact mem_product.mpr ⟨bucket_mem ha (by push_cast; linarith)
        (by push_cast; linarith), bucket_mem hd hl hu⟩
    · intro z hz w hw he
      have hz' := (hS z hz).2.2.2
      have hw' := (hS w hw).2.2.2
      have dh : z.2 - z.1 = w.2 - w.1 :=
        bucket_unique (A := -X) ha (congrArg Prod.fst he)
          ((shift_dvd hs hz').modEq_zero_int.trans (shift_dvd hs hw').modEq_zero_int.symm)
      have hh : z.1 = w.1 :=
        bucket_unique (A := A) hd (congrArg Prod.snd he) (one_class hg hz' hw' dh)
      exact Prod.ext hh (by omega)
  rw [card_product] at hcard
  have hh : (S.card : ℝ) ≤ ((bins (2 * X) a).card : ℝ) * (bins U d).card := by
    exact_mod_cast hcard
  have hm' : (a : ℝ) * d = g := by exact_mod_cast hm
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  calc
    _ ≤ (((bins (2 * X) a).card : ℝ) * (bins U d).card) * g :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = (((bins (2 * X) a).card : ℝ) * a) * (((bins U d).card : ℝ) * d) := by
      rw [← hm']; ring
    _ ≤ _ := mul_le_mul (bins_bound ha (by linarith)) (bins_bound hd hU)
      (by positivity) (by positivity)

/-- The bound with explicit constant, also when r² ≡ s² (mod g). -/
theorem count {g r s : ℤ} (hg : 0 < g) (hs : IsCoprime g s)
    {A U X : ℝ} (hU : (g : ℝ) ≤ U) (hX : 0 ≤ X) (S : Finset (ℤ × ℤ))
    (hS : ∀ z ∈ S, A ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ A + U ∧
      |(z.2 : ℝ) - z.1| ≤ X ∧ z.1 * r ^ 2 ≡ z.2 * s ^ 2 [ZMOD g]) :
    (S.card : ℝ) ≤ 4 * U * (X + step g r s) / g := by
  have hg' : 0 < (g : ℝ) := by exact_mod_cast hg
  obtain ⟨ha, _, hd, hm⟩ := step_facts hg r s
  have ha' : 0 < (step g r s : ℝ) := by exact_mod_cast ha
  have hd' : 0 < ((g / step g r s : ℤ) : ℝ) := by exact_mod_cast hd
  have hdg : g / step g r s ≤ g := by nlinarith
  have hdu : ((g / step g r s : ℤ) : ℝ) ≤ U := le_trans (by exact_mod_cast hdg) hU
  have hu := hg'.trans_le hU
  apply (le_div_iff₀ hg').mpr
  calc
    _ ≤ _ := count_exact hg hs hu.le hX S hS
    _ ≤ 2 * (X + step g r s) * (2 * U) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

/-- Indexed version. The disjoint boxes are represented by a label i
and a left endpoint B i. Only uniqueness of the label for each u is
used, and the final interval may be shorter. -/
theorem count_boxes {ι : Type*} {g r s : ℤ} (hg : 0 < g) (hs : IsCoprime g s)
    {A U X : ℝ} (hU : (g : ℝ) ≤ U) (hX : 0 ≤ X)
    (B : ι → ℝ) (S : Finset (ι × ℤ × ℤ))
    (hunique : ∀ z ∈ S, ∀ w ∈ S, z.2.1 = w.2.1 → z.1 = w.1)
    (hS : ∀ z ∈ S, A ≤ (z.2.1 : ℝ) ∧ (z.2.1 : ℝ) ≤ A + U ∧
      B z.1 ≤ (z.2.1 : ℝ) ∧ (z.2.1 : ℝ) ≤ B z.1 + X ∧
      B z.1 ≤ (z.2.2 : ℝ) ∧ (z.2.2 : ℝ) ≤ B z.1 + X ∧
      z.2.1 * r ^ 2 ≡ z.2.2 * s ^ 2 [ZMOD g]) :
    (S.card : ℝ) ≤ 4 * U * (X + step g r s) / g := by
  have hinj : Set.InjOn Prod.snd (S : Set (ι × ℤ × ℤ)) := by
    intro z hz w hw he
    exact Prod.ext (hunique z hz w hw (congrArg Prod.fst he)) he
  rw [← card_image_of_injOn hinj]
  apply count (A := A) hg hs hU hX
  intro pair hp
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hS z hz
  exact ⟨h₁, h₂, abs_le.mpr ⟨by linarith, by linarith⟩, h₇⟩

end
end GrossCrossings.Directional.HighCollision
