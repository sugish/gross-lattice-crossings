import GrossCrossings.Directional.LensCellDims36

/-! Dimension accounting for products of coordinate subspheres. -/

namespace GrossCrossings.Directional.LensSliceDims38

private theorem budget {p b : ℕ} (hp : p.Prime) (hb : 1 ≤ b) :
    let C := b * (p-1)
    let P := p^b
    let Q := p^(2*C)
    let q := p^(2*C+b)
    let r := P-C
    let t := 2*Q-1
    let w := 2*C-2
    0 < r ∧ r < q ∧ 2*(t*P) + w + 2*r + 2 = 4*q := by
  intro C P Q q r t w
  have h := LensCellDims36.dims hp hb
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel] at h
  have hP : C + 1 ≤ P := h.P_ge
  have hC : 0 < C := h.C_pos
  have hq : P < q := h.q_gt
  have ht : t * (2*P) + 2*P = 4*q := h.td_eq
  rw [Nat.mul_left_comm t 2 P] at ht
  omega

/-- Removing a total of r coordinates leaves the same dimension for every
split between the two sphere factors. Both residual ranks are positive. -/
theorem cut {p b : ℕ} (hp : p.Prime) (hb : 1 ≤ b) :
    let C := b * (p-1)
    let P := p^b
    let Q := p^(2*C)
    let q := p^(2*C+b)
    let r := P-C
    let t := 2*Q-1
    let w := 2*C-2
    0 < r ∧ r < q ∧ (∀ i : ℕ, i ≤ r → 0 < q-i ∧ 0 < q-(r-i) ∧
      (2*(q-i)-1) + (2*(q-(r-i))-1) = 2*(t*P)+w) := by
  intro C P Q q r t w
  obtain ⟨hr, hq, hd⟩ := budget hp hb
  change r < q at hq
  change 2*(t*P) + w + 2*r + 2 = 4*q at hd
  refine ⟨hr, hq, ?_⟩
  intro i hi
  omega

/-- Every additional initial zero coordinate lowers the dimension by two. -/
theorem deficit {p b : ℕ} (hp : p.Prime) (hb : 1 ≤ b) :
    let C := b * (p-1)
    let P := p^b
    let Q := p^(2*C)
    let q := p^(2*C+b)
    let r := P-C
    let t := 2*Q-1
    let w := 2*C-2
    ∀ i j : ℕ, r ≤ i+j → i < q → j < q →
      (2*(q-i)-1) + (2*(q-j)-1) + 2*(i+j-r) = 2*(t*P)+w := by
  intro C P Q q r t w i j hij hi hj
  obtain ⟨_, _, hd⟩ := budget hp hb
  change 2*(t*P) + w + 2*r + 2 = 4*q at hd
  omega

/-- Bound valid for every admissible pair of first nonzero indices. -/
theorem cut_le {p b : ℕ} (hp : p.Prime) (hb : 1 ≤ b) :
    let C := b * (p-1)
    let P := p^b
    let Q := p^(2*C)
    let q := p^(2*C+b)
    let r := P-C
    let t := 2*Q-1
    let w := 2*C-2
    ∀ i j : ℕ, r ≤ i+j → i < q → j < q →
      (2*(q-i)-1) + (2*(q-j)-1) ≤ 2*(t*P)+w := by
  intro C P Q q r t w i j hij hi hj
  exact (Nat.le_add_right _ _).trans_eq (deficit hp hb i j hij hi hj)

#print axioms cut
#print axioms deficit
#print axioms cut_le

end GrossCrossings.Directional.LensSliceDims38
