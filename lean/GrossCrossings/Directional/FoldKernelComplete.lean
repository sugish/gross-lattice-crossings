import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination

/-! Extending the one-sided square sum in (C5).
No unit condition on the signed gap is imposed. -/
noncomputable section
namespace GrossCrossings.Directional.FoldKernel.Complete
open Finset

variable {d : ℕ} [NeZero d]

/-- A reduced pair and its chosen signed gap at a fixed first modulus.
The second numerator is represented by its least nonnegative integer. -/
structure Label (d : ℕ) [NeZero d] where
  g : ℤ
  e : ℕ
  j : (ZMod d)ˣ
  l : ℕ
  hl : l < e
  hunit : l.Coprime e
  valid : ∃ z : ℤ, (e:ℤ) * ((j : ZMod d).val:ℤ) - (d:ℤ) * l = g + (d:ℤ) * e * z

def coord (a : Label d) : ℤ × ℕ × ZMod d := (a.g, a.e, (↑a.j⁻¹ : ZMod d))

/-- The second numerator is forced. This is integer cancellation,
not cancellation of a residue that might be a nonunit. -/
theorem second_unique (e j l l' : ℕ) (g : ℤ) (hl : l < e) (hl' : l' < e)
    (h : ∃ z : ℤ, (e:ℤ)*j - (d:ℤ)*l = g + (d:ℤ)*e*z)
    (h' : ∃ z : ℤ, (e:ℤ)*j - (d:ℤ)*l' = g + (d:ℤ)*e*z) : l = l' := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨w, hw⟩ := h'
  have hd : (d:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hm : (l:ℤ) ≡ (l':ℤ) [ZMOD (e:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨z-w, mul_left_cancel₀ hd ?_⟩
    linear_combination hz - hw
  change (l:ℤ) % e = (l':ℤ) % e at hm
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hl),
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast hl')] at hm
  exact_mod_cast hm

theorem coord_injective : Function.Injective (coord (d:=d)) := by
  rintro ⟨g,e,j,l,hl,hu,h⟩ ⟨g',e',j',l',hl',hu',h'⟩ he
  simp only [coord, Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,hj⟩ := he
  have hj' : j = j' := inv_injective (Units.ext hj)
  subst j'
  have heq := second_unique (d:=d) e (j : ZMod d).val l l' g hl hl' h h'
  subst l'
  rfl

/-- The image is supported on the congruence gu = e mod d. -/
theorem coord_valid (a : Label d) :
    (a.g : ZMod d) * (↑a.j⁻¹ : ZMod d) = (a.e : ZMod d) := by
  obtain ⟨z,hz⟩ := a.valid
  have he := congrArg (fun t : ℤ => (t : ZMod d)) hz
  simp at he
  rw [← he, mul_assoc, Units.mul_inv, mul_one]

/-- Enlarge the sets of gaps and partner denominators, drop the partner
unit and occurrence conditions, then complete the inverse variable.
The input is any nonnegative function, for example the squared norm of V. -/
theorem square_extension (I : Finset (Label d)) (G : Finset ℤ) (E : Finset ℕ)
    (V : ZMod d → ℂ) (hg : ∀ a ∈ I, a.g ∈ G) (he : ∀ a ∈ I, a.e ∈ E) :
    (∑ a ∈ I, ‖V (↑a.j⁻¹)‖^2) ≤
      ∑ g ∈ G, ∑ e ∈ E, ∑ u : ZMod d with (g : ZMod d)*u = (e : ZMod d), ‖V u‖^2 := by
  classical
  let S := (G ×ˢ (E ×ˢ (univ : Finset (ZMod d)))).filter
    (fun z => (z.1 : ZMod d) * z.2.2 = (z.2.1 : ZMod d))
  have hs : I.image coord ⊆ S := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hg a ha, mem_product.mpr
      ⟨he a ha,mem_univ _⟩⟩, coord_valid a⟩
  have h : (∑ z ∈ I.image coord, ‖V z.2.2‖^2) ≤ ∑ z ∈ S, ‖V z.2.2‖^2 :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
  rw [sum_image coord_injective.injOn] at h
  simpa only [coord, S, sum_filter, sum_product] using h

end GrossCrossings.Directional.FoldKernel.Complete
