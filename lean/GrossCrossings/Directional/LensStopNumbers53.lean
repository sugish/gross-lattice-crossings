import GrossCrossings.Directional.LensStopFull53
import GrossCrossings.Directional.LensDirect46All
import GrossCrossings.Directional.LensDirect46Compare

/-! # Rank and dimension bookkeeping at the cube

The direct finite test has last exponent N. The full coefficient system
has last failed complex rank K. At the cube, 2K-1 equals 2N+1.
The statements compare integers and coefficient systems. They do not
assume or assert a passage to topological complexity.
-/

namespace GrossCrossings.Directional.LensStop53

open LensRelative52 LensTwoCarriesGeneral47 LensDirect46 LensDual46

variable {p : ℕ}

/-- The last exponent supplied by the finite presentation at A=3. -/
noncomputable def cubeN (p : ℕ) := 2*p^3-2-LensOpt46.cut p 3

theorem cubeN_last (hp : p.Prime) (h3 : 3 ≤ p) :
    IsGreatest {N : ℕ | ∃ d : ℕ, d < p^3-1 ∧ N+d+2 = 2*p^3 ∧
      detected hp (F d (p^3) N)} (cubeN p) :=
  all_last hp h3 le_rfl

/-- The two widths coincide. The ranks differ by one. -/
theorem cube_width (hp : p.Prime) (h3 : 3 ≤ p) :
    LensOpt46.cut p 3 = p^2+p-2 ∧
    width (p^3) (K p 3) = LensOpt46.cut p 3 ∧
    K p 3 = cubeN p + 1 ∧ p^3 ≤ K p 3 ∧ K p 3 < 2*p^3 := by
  have hc : LensOpt46.cut p 3 = (p+1)*p-2 :=
    family_cut (h := 2) (s := 1) hp h3 le_rfl (by simp) (by rw [Nat.mul_one]; omega)
  rw [Nat.succ_mul, ← pow_two] at hc
  have ha := (cut_admissible_iff hp h3 3).mpr le_rfl
  have h₂ := Nat.pow_le_pow_left h3 2
  unfold cubeN LensRelative52.width K
  rw [show (3:ℕ)-1=2 by decide]
  omega

/-- Compare the two numerical outputs, without a geometric hypothesis. -/
theorem cube_plus_one (hp : p.Prime) (h3 : 3 ≤ p) :
    2*K p 3 - 1 = 2*cubeN p+1 ∧
    2*K p 3 = (2*cubeN p+1)+1 := by
  have h := (cube_width hp h3).2.2.1
  omega

/-- Both maxima and their one-unit numerical difference. -/
theorem cube_comparison (hp : p.Prime) (h3 : 3 ≤ p) :
    IsGreatest {k | ¬ System p (p^3) k} (K p 3) ∧
    IsGreatest {N : ℕ | ∃ d : ℕ, d < p^3-1 ∧ N+d+2 = 2*p^3 ∧
      detected hp (F d (p^3) N)} (cubeN p) ∧
    2*K p 3 = (2*cubeN p+1)+1 :=
  ⟨last_full hp h3 le_rfl,cubeN_last hp h3,(cube_plus_one hp h3).2⟩

private theorem first_solution (hp : p.Prime) (h3 : 3 ≤ p) :
    System p (p^3) (K p 3+1) := by
  by_contra h
  exact (Nat.lt_succ_self _).not_ge ((last_full hp h3 (A := 3) le_rfl).2 h)

theorem three_numbers :
    IsGreatest {k | ¬ System 3 27 k} 43 ∧ System 3 27 44 ∧
    width 27 43 = 10 ∧ cubeN 3 = 42 ∧ 2*cubeN 3+1 = 85 ∧
    2*43 = (86:ℕ) ∧ 4*27+1-2*43 = (23:ℕ) := by
  have hp : Nat.Prime 3 := by decide
  have h := (cube_width hp le_rfl).2.2.1
  change 43 = cubeN 3+1 at h
  exact ⟨last_full hp le_rfl (A := 3) le_rfl,first_solution hp le_rfl,
    rfl,by omega,by omega,rfl,rfl⟩

theorem five_numbers :
    IsGreatest {k | ¬ System 5 125 k} 221 ∧ System 5 125 222 ∧
    width 125 221 = 28 ∧ cubeN 5 = 220 ∧ 2*cubeN 5+1 = 441 ∧
    2*221 = (442:ℕ) ∧ 4*125+1-2*221 = (59:ℕ) := by
  have hp : Nat.Prime 5 := by decide
  have h := (cube_width hp (by decide)).2.2.1
  change 221 = cubeN 5+1 at h
  exact ⟨last_full hp (by decide) (A := 3) le_rfl,first_solution hp (by decide),
    rfl,by omega,by omega,rfl,rfl⟩

theorem seven_numbers :
    IsGreatest {k | ¬ System 7 343 k} 631 ∧ System 7 343 632 ∧
    width 343 631 = 54 ∧ cubeN 7 = 630 ∧ 2*cubeN 7+1 = 1261 ∧
    2*631 = (1262:ℕ) ∧ 4*343+1-2*631 = (111:ℕ) := by
  have hp : Nat.Prime 7 := by decide
  have h := (cube_width hp (by decide)).2.2.1
  change 631 = cubeN 7+1 at h
  exact ⟨last_full hp (by decide) (A := 3) le_rfl,first_solution hp (by decide),
    rfl,by omega,by omega,rfl,rfl⟩

#print axioms cube_comparison
#print axioms three_numbers
#print axioms five_numbers
#print axioms seven_numbers

end GrossCrossings.Directional.LensStop53
