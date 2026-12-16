import GrossCrossings.Directional.GrossLimits

/-!
# Finite primitive shells and attainment of the intrinsic maximum

For every positive discriminant parameter the sets counted by `reps` are
finite. At sufficiently large primes the least common cutoff is also
a largest first strict excess, attained by two actual Hamilton subrings.
-/

namespace GrossCrossings.Directional.GrossBridge
open Matrix GrossModel OrderGram OrderSubring

variable {p : ℕ}

/-- An ordinary Gross shell is the image of a finite integral norm shell. -/
theorem gross_shell_finite (hp : 0 < p) {S : Subring H} (O : TraceBasis p S) (n : ℤ) :
    {z : lattice S | Quaternion.normSq z.val = (n:ℝ)}.Finite := by
  let D := (O.toOrderBasis.presentation hp).datum 0
  apply (Set.finite_range (fun v : Lines.Shell D n => chart hp O v.val)).subset
  intro z hz
  obtain ⟨v,rfl⟩ := (chart hp O).surjective z
  change Quaternion.normSq (chart hp O v).val = (n:ℝ) at hz
  rw [chart_norm,Int.cast_inj] at hz
  exact ⟨⟨v,hz⟩,rfl⟩

/-- Every shell counted by the intrinsic primitive representation number
is finite, including the empty shells. -/
theorem primitive_shell_finite (hp : 0 < p) {S : Subring H} (O : TraceBasis p S) (n : ℤ) :
    {z : lattice S | Primitive z ∧ Quaternion.normSq z.val = (n:ℝ)}.Finite :=
  (gross_shell_finite hp O n).subset fun _ hz => hz.2

/-- The first positive excess of S over T attains the least common cutoff.
In particular there are actual, nonisometric Gross lattices at these primes. -/
theorem grossMaximum_attained (hp : p.Prime) (hs : 1468408 ≤ p) :
    ∃ S T : Subring H, Nonempty (TraceBasis p S) ∧ Nonempty (TraceBasis p T) ∧
      ¬ Isometric S T ∧
      IsLeast {n : ℤ | 0 < n ∧ reps T n < reps S n} (grossMaximum p : ℤ) := by
  have hpos := gross_sixth hp hs
  have h : ¬ OrderCovers p (grossMaximum p - 1) := by
    intro h'
    have hle : grossMaximum p ≤ grossMaximum p - 1 :=
      Nat.sInf_le (s := {b | OrderCovers p b}) h'
    omega
  unfold OrderCovers at h
  push Not at h
  obtain ⟨S,T,hS,hT,hne,hsmall⟩ := h
  obtain ⟨n,hn,hB,hd⟩ := (gross_cover hp (by omega) S T hS hT).resolve_left hne
  have hlo (m : ℤ) (hm : 0 < m) (hex : reps T m < reps S m) : (grossMaximum p : ℤ) ≤ m := by
    by_contra! ht
    exact not_le.mpr hex (hsmall m hm (by omega))
  have he : n = (grossMaximum p : ℤ) := le_antisymm hB (hlo n hn hd)
  refine ⟨S,T,hS,hT,hne,⟨he ▸ hn,he ▸ hd⟩,?_⟩
  exact fun m hm => hlo m hm.1 hm.2

/-- The common cutoff is exactly the largest of the first strict
excesses over ordered nonisometric pairs. -/
theorem grossMaximum_isGreatest (hp : p.Prime) (hs : 1468408 ≤ p) :
    IsGreatest {m : ℤ | ∃ S T : Subring H,
      Nonempty (TraceBasis p S) ∧ Nonempty (TraceBasis p T) ∧ ¬ Isometric S T ∧
      IsLeast {n : ℤ | 0 < n ∧ reps T n < reps S n} m} (grossMaximum p : ℤ) := by
  refine ⟨grossMaximum_attained hp hs,?_⟩
  rintro m ⟨S,T,hS,hT,hne,hfirst⟩
  obtain ⟨n,hn,hB,hd⟩ := (gross_cover hp (by omega) S T hS hT).resolve_left hne
  exact (hfirst.2 (show 0 < n ∧ _ from ⟨hn,hd⟩)).trans hB

end GrossCrossings.Directional.GrossBridge
