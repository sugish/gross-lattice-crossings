import GrossCrossings.Directional.LensBridge45

/-! # Representatives of multiples pulled back along one projection -/

namespace GrossCrossings.Directional.LensPure45

open LensSphere31 LensJoinDim41 LensFactorLift42 LensPowerSteps43
open LensBased44 LensLiftSteps44 LensAddition44 LensRestrictClass44

variable {p N m n : ℕ} [NeZero p] [Fintype (C p)]

/-- Each transfer raises the threshold on the selected factor by one.
Taking an integer multiple preserves the resulting south locus. -/
theorem powers (hn : 0 < n) (hk : 2*n < m) (hN : m < N) (hd : m+1 < 4*n)
    {f : X p N m → E n × ℝ} (hf : Good (2*n) f) (side : Bool)
    (i : ℕ) (hi : i ≤ m-2*n) (a : ℤ) :
    letI := addition p N m n (2*n-2) hd
    ∃ u, cls u = a • ((p^i : ℕ) • cls (pull side f (weaken (show 2*n-2 < 2*n by omega) hf))) ∧
      ∀ x, dim (pr side x).val.val < 2*n+i → u.val x = (0,-1) := by
  let _ := addition p N m n (2*n-2) hd
  obtain ⟨g,hg,hclass⟩ := LensClassPower44.powers (s := 2*n-2) (by omega) hk.le hi hN hd hf
  have hs : 2*n-2 < 2*n+i := by omega
  obtain ⟨u,hu,hl⟩ := LensPiece44.zsmul hd (pull side g (weaken hs hg)) a
  rw [hclass side] at hu
  exact ⟨u,hu,fun x hx => hl x (pull_low side hs hg x hx)⟩

/-- One transfer makes the class vanish on the entire product 2n-skeleton. -/
theorem ker (hn : 0 < n) (hk : 2*n < m) (hN : m < N) (hd : m+1 < 4*n)
    {f : X p N m → E n × ℝ} (hf : Good (2*n) f) (side : Bool) :
    letI := addition p N m n (2*n-2) hd
    letI := addition p N (2*n) n (2*n-2) (by omega)
    p • cls (pull side f (weaken (show 2*n-2 < 2*n by omega) hf)) ∈ (res hk.le hd).ker := by
  let _ := addition p N m n (2*n-2) hd
  let _ := addition p N (2*n) n (2*n-2) (by omega)
  obtain ⟨u,hu,hl⟩ := powers hn hk hN hd hf side 1 (by omega) 1
  rw [pow_one, one_smul] at hu
  apply (LensKernel44.mem_ker_iff_exists hk.le hd (show 2*n-2 ≤ 2*n by omega) _).mpr
  exact ⟨u,hu,fun x hx => hl x (Nat.lt_succ_of_le ((dim_pr_le side x).trans hx))⟩

#print axioms powers
#print axioms ker

end GrossCrossings.Directional.LensPure45
