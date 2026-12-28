import GrossCrossings.Directional.BlockUnitBox

/-!
# A uniform rectangle estimate for each divisor

The main term is the area divided by 4d. The error uses only the side
lengths and applies unchanged to large divisors.
-/

namespace GrossCrossings.Directional.BlockUnit

open GrossCrossings.Directional.ReturnArithmetic Finset
noncomputable section

variable {l r s t : ℝ} {a b u i j d : ℤ}

theorem odd_divisor {m : ℤ} (ho : Odd d) (hd : m ∣ d) : Odd m := by
  obtain ⟨r, hr⟩ := hd
  obtain ⟨k, hk⟩ := ho
  refine ⟨m/2, ?_⟩
  by_contra hn
  have he : m = 2*(m/2) := by omega
  have hin : d = 2*((m/2)*r) := by rw [hr]; nth_rw 1 [he]; ring
  omega

/-- Count points with prescribed parity and linear coordinate divisible by d. -/
def kernelCount (a b u i j d e f : ℤ) (l r s t : ℝ) : ℝ :=
  ∑ x ∈ progression l r 2 e, ∑ y ∈ progression s t 2 f,
    if d ∣ pairing a b u i j x y then 1 else 0

theorem kernel_error (hl : l ≤ r) (hs : s ≤ t) (hd : 0 < d) (ho : Odd d)
    (h : LinearTest a b u i j d) (e f : ℤ) :
    |kernelCount a b u i j d e f l r s t - (r-l)*(t-s)/(4*d)| ≤
      (r-l)/2+(t-s)/2+1 := by
  let g : ℤ := Int.gcd d (a*j-u*i)
  let m := d/g
  have hg : g ∣ d := Int.gcd_dvd_left _ _
  have he : g*m = d := Int.mul_ediv_cancel' hg
  have hg₀ : 0 < g := by
    have h₁ : 0 ≤ g := by unfold g; positivity
    exact lt_of_le_of_ne h₁ (fun hz => hd.ne' (by rw [← he, ← hz, zero_mul]))
  have hm₀ : 0 < m := pos_of_mul_pos_right (show 0 < g*m by omega) hg₀.le
  have hm : m ∣ d := he ▸ dvd_mul_left m g
  unfold kernelCount
  rw [← sum_filter_of_ne (p := fun x => g ∣ x) (by
    intro x _ hx
    by_contra hn
    apply hx
    apply sum_eq_zero
    intro y _
    rw [if_neg (fun hxy => hn (first_period h hxy))])]
  apply box_error hl hs hg₀ hm₀ he
  · obtain ⟨v, hv⟩ := parity_residue (odd_divisor ho hg) e 0
    refine ⟨v, ?_⟩
    ext x
    rw [mem_filter, mem_progression, mem_progression, ← hv, and_assoc]
    simp [Int.modEq_iff_dvd]
  intro x hx
  obtain ⟨y, hy⟩ := (exists_second_iff h x).mpr (mem_filter.mp hx).2
  obtain ⟨w, hw⟩ := parity_residue (odd_divisor ho hm) f y
  refine ⟨w, ?_⟩
  rw [← sum_filter]
  have heq : (progression s t 2 f).filter (fun z => d ∣ pairing a b u i j x z) =
      progression s t (2*m) w := by
    ext z
    rw [mem_filter, mem_progression, mem_progression, ← hw, and_assoc, second_iff hd hy]
  rw [heq]
  simp

end
end GrossCrossings.Directional.BlockUnit
