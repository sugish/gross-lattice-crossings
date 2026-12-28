import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite color averages for the mixed moment

The arguments of a coloring are absolute integer edge labels, modeled by
an arbitrary finite type. All tuples use the very same coloring.
-/

namespace GrossCrossings.Directional.ColoredMoment

open Finset

variable {A J : Type*} [Fintype A] [DecidableEq A] [Fintype J]

/-- Any consistent list of prescriptions with r distinct labels is met
by exactly the fraction 3⁻ʳ of all colorings. -/
theorem prescribed (e : J → A) (r : J → Fin 3)
    (hc : ∀ j k, e j = e k → r j = r k) :
    3 ^ (univ.image e).card *
      (univ.filter fun χ : A → Fin 3 => ∀ j, χ (e j) = r j).card =
        Fintype.card (A → Fin 3) := by
  classical
  let s := univ.image e
  let good := univ.filter fun χ : A → Fin 3 => ∀ j, χ (e j) = r j
  let g : A → Fin 3 := fun i =>
    if h : ∃ j, e j = i then r h.choose else 0
  have hg (j : J) : g (e j) = r j := by
    have h : ∃ k, e k = e j := ⟨j, rfl⟩
    simp only [g, dif_pos h]
    exact hc _ _ h.choose_spec
  have hs (j : J) : e j ∈ s := mem_image_of_mem e (mem_univ j)
  let eqv : ((↥s → Fin 3) × ↥good) ≃ (A → Fin 3) :=
    { toFun := fun p i => if h : i ∈ s then p.1 ⟨i,h⟩ else p.2.val i
      invFun := fun χ => (fun i => χ i.val,
        ⟨fun i => if i ∈ s then g i else χ i, mem_filter.mpr
          ⟨mem_univ _, fun j => by simp only [if_pos (hs j), hg]⟩⟩)
      left_inv := by
        rintro ⟨x,y⟩
        apply Prod.ext
        · funext i
          simp [i.property]
        · apply Subtype.ext
          funext i
          by_cases hi : i ∈ s
          · obtain ⟨j, _, rfl⟩ := mem_image.mp hi
            simp only [if_pos hi, hg, (mem_filter.mp y.property).2 j]
          · simp only [if_neg hi, dif_neg hi]
      right_inv := by
        intro χ
        funext i
        by_cases hi : i ∈ s <;> simp [hi] }
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe] using Fintype.card_congr eqv

/-- A label required to have two different colors kills a joint term. -/
theorem conflict (e : J → A) (r : J → Fin 3) {i j : J}
    (he : e i = e j) (hr : r i ≠ r j) :
    (univ.filter fun χ : A → Fin 3 => ∀ k, χ (e k) = r k) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro χ hχ
  have h := (mem_filter.mp hχ).2
  exact hr ((h i).symm.trans ((congrArg χ he).trans (h j)))

/-- The factor for a single triangle, with no assumption on its labels. -/
theorem triple (e : Fin 3 → A) :
    27 * (univ.filter fun χ : A → Fin 3 => ∀ j, χ (e j) = j).card =
      if Function.Injective e then Fintype.card (A → Fin 3) else 0 := by
  by_cases h : Function.Injective e
  · rw [if_pos h]
    have ht := prescribed e id (fun _ _ hk => h hk)
    simpa [card_image_of_injective _ h] using ht
  · rw [if_neg h]
    unfold Function.Injective at h
    push Not at h
    obtain ⟨i, j, he, hr⟩ := h
    simpa using congrArg (fun s : Finset (A → Fin 3) => 27 * s.card)
      (conflict e id he hr)

/-- The mean identity is linear, including for complex Fourier summands. -/
theorem color_mean {ι : Type*} (s : Finset ι) (e : ι → Fin 3 → A) (v : ι → ℂ) :
    (Fintype.card (A → Fin 3) : ℂ) *
      (∑ i ∈ s, if Function.Injective (e i) then v i else 0) =
    27 * ∑ χ : A → Fin 3, ∑ i ∈ s, if ∀ j, χ (e i j) = j then v i else 0 := by
  rw [mul_sum, sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have ht := congrArg (Nat.cast : ℕ → ℂ) (triple (e i))
  simp only [Nat.cast_mul, Nat.cast_ofNat] at ht
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
  by_cases h : Function.Injective (e i)
  · rw [if_pos h] at ht ⊢
    rw [ht]
  · rw [if_neg h, Nat.cast_zero] at ht
    rw [if_neg h, ht, mul_zero, zero_mul]

/-- Jensen with the exact factor 27², after clearing the denominator.
It applies to the projected complex sum at each integer. -/
theorem color_jensen (F : ℂ) (G : (A → Fin 3) → ℂ)
    (hm : (Fintype.card (A → Fin 3) : ℂ) * F = 27 * ∑ χ, G χ) :
    (Fintype.card (A → Fin 3) : ℝ) * ‖F‖ ^ 2 ≤ 729 * ∑ χ, ‖G χ‖ ^ 2 := by
  let n : ℝ := Fintype.card (A → Fin 3)
  have hn : 0 < n := by
    unfold n
    exact_mod_cast (Fintype.card_pos (α := A → Fin 3))
  have he : n * ‖F‖ = 27 * ‖∑ χ, G χ‖ := by
    simpa [n, norm_mul] using congrArg norm hm
  have hb : ‖∑ χ, G χ‖ ^ 2 ≤ n * ∑ χ, ‖G χ‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa [n] using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) (fun χ => ‖G χ‖)
  apply le_of_mul_le_mul_left _ hn
  change n * (n * ‖F‖ ^ 2) ≤ n * (729 * ∑ χ, ‖G χ‖ ^ 2)
  calc
    _ = (n * ‖F‖)^2 := by ring
    _ = 729 * ‖∑ χ, G χ‖ ^ 2 := by rw [he]; ring
    _ ≤ 729 * (n * ∑ χ, ‖G χ‖ ^ 2) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

end GrossCrossings.Directional.ColoredMoment
