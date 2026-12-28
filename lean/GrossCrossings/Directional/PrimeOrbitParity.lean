import GrossCrossings.Directional.PrimeOrbitWindow
import GrossCrossings.Directional.ReturnArithmetic

/-! # Permutation symmetry and the parity correction on one whole orbit -/

namespace GrossCrossings.Directional.PrimeOrbit

open CubicBox ReturnArithmetic

noncomputable section

variable {p : ℕ} {h : ℝ} {M : ZMat}

/-- The bit records the parity of the indicated mixed entry. -/
def bit (M : ZMat) (i j : Fin 3) : Bool := decide (M i j % 2 = 1)

theorem Window.odd (w : Window h p M) (hp : Odd p) :
    (bit M 0 1 || bit M 0 2 || bit M 1 2) = true := by
  by_contra hc
  simp only [bit, Bool.or_eq_true,decide_eq_true_eq] at hc
  have h01 : M 0 1 % 2 = 0 := by omega
  have h02 : M 0 2 % 2 = 0 := by omega
  have h12 : M 1 2 % 2 = 0 := by omega
  have he : ∀ i j, M i j % 2 = 0 := by
    have diag (i) : M i i % 2 = 0 := by obtain ⟨a,ha⟩ := w.even i; omega
    have flip (i j) (ha : M i j % 2 = 0) : M j i % 2 = 0 := by rw [w.sym.apply i j,ha]
    intro i j
    fin_cases i <;> fin_cases j
    · exact diag 0
    · exact h01
    · exact h02
    · exact flip 0 1 h01
    · exact diag 1
    · exact h12
    · exact flip 0 2 h02
    · exact flip 1 2 h12
    · exact diag 2
  let A : ZMat := Matrix.of fun i j => M i j / 2
  have hA : M = (2:ℤ) • A := by
    ext i j
    change M i j = 2 * (M i j / 2)
    have := he i j
    omega
  have hd := congrArg Matrix.det hA
  rw [w.det,Matrix.det_smul,Fintype.card_fin] at hd
  obtain ⟨a,ha⟩ := hp
  norm_num at hd
  omega

def twice (M : ZMat) : ℤ := parityWeight (bit M 0 1) (bit M 0 2) (bit M 1 2)

theorem twice_nonneg (M : ZMat) : 0 ≤ twice M := by
  unfold twice parityWeight
  split_ifs <;> decide

theorem bit_signed (M : ZMat) (K : ReducedLabel) (i j : Fin 3) :
    bit (signedGram M (liftLabel K)) i j = bit M (K.1 i) (K.1 j) := by
  unfold bit
  rw [signedGram_apply]
  apply decide_eq_decide.mpr
  change sign ((liftLabel K).2 i) * M (K.1 i) (K.1 j) * sign ((liftLabel K).2 j) % 2 = 1 ↔ _
  cases (liftLabel K).2 i <;> cases (liftLabel K).2 j <;> simp [sign]

/-- Relabel old columns as (2,0,1), keeping the free signs in place. -/
private def cycle : Equiv.Perm (Fin 3) :=
  (Equiv.swap 0 1).trans (Equiv.swap 1 2)

private def turn : Equiv.Perm ReducedLabel where
  toFun K := (cycle.trans K.1, K.2)
  invFun K := (cycle.symm.trans K.1, K.2)
  left_inv K := Prod.ext (Equiv.ext fun i => congrArg K.1 (cycle.apply_symm_apply i)) rfl
  right_inv K := Prod.ext (Equiv.ext fun i => congrArg K.1 (cycle.symm_apply_apply i)) rfl

private theorem rotate (hs : M.IsSymm) (K : ReducedLabel) :
    let B := fun J : ReducedLabel => signedGram M (liftLabel J)
    bit (B (turn K)) 0 1 = bit (B K) 0 2 ∧
    bit (B (turn K)) 0 2 = bit (B K) 1 2 ∧
    bit (B (turn K)) 1 2 = bit (B K) 0 1 := by
  simp only [bit_signed]
  change bit M (K.1 2) (K.1 0) = bit M (K.1 0) (K.1 2) ∧
    bit M (K.1 2) (K.1 1) = bit M (K.1 1) (K.1 2) ∧
    bit M (K.1 0) (K.1 1) = bit M (K.1 0) (K.1 1)
  unfold bit
  rw [hs.apply (K.1 0) (K.1 2),hs.apply (K.1 1) (K.1 2)]
  exact ⟨rfl,rfl,rfl⟩

/-- The weight 3/(number of odd entries) applies when entry 01 is odd.
The sum of the doubled integer weights over the reduced labels is 48. -/
theorem label_total (w : Window h p M) (hp : Odd p) :
    ∑ K : ReducedLabel, twice (signedGram M (liftLabel K)) = 48 := by
  let B := fun K : ReducedLabel => signedGram M (liftLabel K)
  let x := fun K => bit (B K) 0 1
  let y := fun K => bit (B K) 0 2
  let z := fun K => bit (B K) 1 2
  have ho (K) (_ : K ∈ Finset.univ) : (x K || y K || z K) = true :=
    (w.signed (liftLabel K)).odd hp
  have hrot (K) : x (turn K) = y K ∧ y (turn K) = z K ∧ z (turn K) = x K :=
    rotate w.sym K
  have hy : ∑ K, parityWeight (y K) (z K) (x K) = ∑ K, parityWeight (x K) (y K) (z K) := by
    rw [← Equiv.sum_comp turn (fun K => parityWeight (x K) (y K) (z K))]
    exact Finset.sum_congr rfl fun K _ => by rw [(hrot K).1,(hrot K).2.1,(hrot K).2.2]
  have hz : ∑ K, parityWeight (z K) (x K) (y K) = ∑ K, parityWeight (x K) (y K) (z K) := by
    refine Eq.trans ?_ hy
    rw [← Equiv.sum_comp turn (fun K => parityWeight (y K) (z K) (x K))]
    exact Finset.sum_congr rfl fun K _ => by rw [(hrot K).1,(hrot K).2.1,(hrot K).2.2]
  refine (parity_total Finset.univ x y z ho hy hz).trans ?_
  simp [Fintype.card_perm, Nat.factorial]

theorem copies_total (w : Window h p M) (hp : p.Prime) (hp' : 64 ≤ p)
    (h0 : 0 ≤ h) (h1 : 4*h ≤ 1) : ∑ A ∈ copies M, twice A = 48 := by
  obtain ⟨hd,ho⟩ := w.entries hp hp' h0 h1
  rw [copies,Finset.sum_image (reduced_injective hd ho).injOn]
  exact label_total w (hp.odd_of_ne_two (by omega))

end
end GrossCrossings.Directional.PrimeOrbit
