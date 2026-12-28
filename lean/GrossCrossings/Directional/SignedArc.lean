import GrossCrossings.Directional.SignedGap
import GrossCrossings.Directional.GapArc

/-! Exact triangular correlation on a grid containing the rational labels. -/

namespace GrossCrossings.Directional.SignedGap

open Finset
open scoped ComplexConjugate

noncomputable section
variable {d : ℕ} [NeZero d] {ι : Type*}

def arc (d M : ℕ) : Finset (ZMod d) :=
  (range M).image (fun u : ℕ => (u : ZMod d))

variable (x : ι → ZMod d) {i j : ι} {M : ℕ}

theorem overlap_right (h : (x i - x j).val + M ≤ d) :
    overlap x (arc d M) i j = M - (x i - x j).val := by
  let r := (x i - x j).val
  have hh : r + M ≤ d := h
  have eq : (r : ZMod d) = x i - x j := ZMod.natCast_zmod_val _
  have eta (u : ℕ) : x i + u - x j = ((r + u : ℕ) : ZMod d) := by
    rw [Nat.cast_add, eq]
    abel
  unfold overlap
  change _ = M - r
  rw [← card_range (M - r)]
  symm
  apply card_bij' (fun (u : ℕ) _ => x i + u) (fun t _ => (t - x i).val)
  · intro u hu
    have hu' := mem_range.mp hu
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · exact mem_image.mpr ⟨u, mem_range.mpr (by omega), by simp⟩
    · exact mem_image.mpr ⟨r+u, mem_range.mpr (by omega), (eta u).symm⟩
  · intro t ht
    obtain ⟨_, hi, hj⟩ := mem_filter.mp ht
    obtain ⟨u, hu, he⟩ := mem_image.mp hi
    obtain ⟨v, hv, hf⟩ := mem_image.mp hj
    replace hu := mem_range.mp hu
    replace hv := mem_range.mp hv
    have ht' : x i + u = t := by rw [he]; abel
    rw [← ht', eta] at hf
    have hv' := congrArg ZMod.val hf
    rw [ZMod.val_natCast_of_lt (by omega : v < d),
        ZMod.val_natCast_of_lt (by omega : r + u < d)] at hv'
    rw [← he, ZMod.val_natCast_of_lt (by omega : u < d)]
    exact mem_range.mpr (by omega)
  · intro u hu
    have hu' := mem_range.mp hu
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega : u < d)]
  · intro t _
    rw [ZMod.natCast_zmod_val]
    abel

def dist (u v : ZMod d) : ℕ := min (u - v).val (v - u).val

theorem triangular (hm : 2*M ≤ d) (i j : ι) :
    overlap x (arc d M) i j = M - dist (x i) (x j) := by
  have h : (x i - x j).val + (x j - x i).val ≤ d := by
    rw [show x j - x i = -(x i - x j) by abel]
    by_cases hz : x i - x j = 0
    · simp [hz]
    let : NeZero (x i - x j) := ⟨hz⟩
    rw [ZMod.val_neg_of_ne_zero]
    have := ZMod.val_lt (x i - x j)
    omega
  unfold dist
  by_cases hl : (x i - x j).val ≤ (x j - x i).val
  · rw [min_eq_left hl, overlap_right x (by omega)]
  · have e : overlap x (arc d M) i j = overlap x (arc d M) j i := by
      simp only [overlap, and_comm]
    rw [min_eq_right (by omega), e, overlap_right x (by omega)]

theorem arc_bound (L : Finset ι) (a : ι → ℂ)
    (hm : 2*M ≤ d) (I : Finset (ZMod d))
    (hi : ∀ k ∈ I, ∃ r : ℤ, (r : ZMod d) = k ∧ 8 * |r| * (M:ℤ) ≤ (d:ℤ)) :
    ((M:ℝ)/2)^2 * (∑ k ∈ I, ‖phase L x a k‖ ^ 2) ≤
      (d:ℝ) * (equal L x a (arc d M) +
        ∑ i ∈ L, ∑ j ∈ L, if x i = x j then 0 else
          ((M - dist (x i) (x j) : ℕ) : ℝ) * (a i * conj (a j)).re) := by
  have h := signed_bound L x a (arc d M) I (r := (M:ℝ)/2) (by positivity) (by
    intro k hk
    obtain ⟨r,rfl,hr⟩ := hi k hk
    exact arc_lower (by omega) r hr)
  simpa only [cross, triangular x hm] using h

end
end GrossCrossings.Directional.SignedGap
