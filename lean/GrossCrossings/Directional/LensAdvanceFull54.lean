import GrossCrossings.Directional.LensAdvanceLeft54
import GrossCrossings.Directional.LensAdvanceRight54
import GrossCrossings.Directional.LensAdvanceSelected54
import GrossCrossings.Directional.LensAdvanceLift54

/-!
# All ranks for the full coefficient equations

Multiplication by x+y sends any solution at k to one at k+1.
The sharp last failure therefore separates two entire intervals.
No implication from solvability to the existence of a map is used.
-/

namespace GrossCrossings.Directional.LensAdvance54

open LensStop53 LensRelative52 LensTwoCarriesGeneral47

variable {p Q k A : ℕ}

theorem cartan_succ {f : ℕ → ℤ} (hp : p.Prime) (hQ : 0 < Q) (hk : Q ≤ k)
    (hf : Cartan p Q k f) : Cartan p Q (k+1) (step f) := by
  intro a i ha hi
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  change lhs p Q (Q-1-width Q (k+1)) (step f) (a+1) i =
    ((k+1).choose (a+1) : ZMod p) * rhs p (step f) (a+1) i
  have hp2 := hp.two_le
  have h₁ : i+(p-1)*(a+1)+1 ≤ width Q k := by
    unfold width at hi ⊢
    rw [Nat.mul_succ] at hi ⊢
    omega
  have hw : width Q k ≤ Q-1 := by unfold width; omega
  have hb : Q-1-width Q (k+1) = Q-1-width Q k + 1 := by
    unfold width at h₁ ⊢
    omega
  have h₂ := h₁
  rw [Nat.mul_succ] at h₂
  rw [hb, lhs_step hp _ f a i (h₁.trans hw), old hf (a+1) i (by omega),
    old hf (a+1) (i+1) (by omega), old hf a i (by omega), old hf a (i+p) (by omega),
    ← mul_sub, ← mul_sub, ← rhs_diff, ← rhs_step hp, Nat.choose_succ_succ, Nat.cast_add]
  ring

theorem system_succ (hp : p.Prime) (hQ : 0 < Q) (hk : Q ≤ k)
    (h : System p Q k) : System p Q (k+1) := by
  obtain ⟨f,g,hf,hg,hl⟩ := h
  exact ⟨step f, step g, cartan_succ hp hQ hk hf, cartan_succ hp hQ hk hg, step_lift hQ hk hl⟩

theorem advance (hp : p.Prime) (hQ : 0 < Q) (hk : Q ≤ k)
    (h : System p Q k) {j : ℕ} (hj : k ≤ j) : System p Q j := by
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ n hn ih => exact system_succ hp hQ (hk.trans hn) ih

theorem solvable_iff (hp : p.Prime) (h3 : 3 ≤ p) (hA : 3 ≤ A) (hk : p^A ≤ k) :
    System p (p^A) k ↔ K p A < k := by
  refine ⟨fun h => lt_of_not_ge fun hle => ?_, solution hp h3 hA⟩
  exact (last_full hp h3 hA).1 (advance hp (pow_pos hp.pos _) hk h hle)

theorem five_iff (hk : 125 ≤ k) : System 5 125 k ↔ 222 ≤ k :=
  solvable_iff (p := 5) (A := 3) (by decide) (by decide) le_rfl hk

#print axioms cartan_succ
#print axioms system_succ
#print axioms solvable_iff
#print axioms five_iff

end GrossCrossings.Directional.LensAdvance54
