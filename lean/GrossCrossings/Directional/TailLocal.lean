import Mathlib.Data.Int.ModEq

/-!
# Local restrictions for an index-six block near the lower endpoint

Only the residues modulo 3, 4 and 8 enter the finite checks. None of the
lemmas requires that p be prime or the block (6,W,b) be primitive.
-/
namespace GrossCrossings.Directional

private theorem tail_rep {m : ℕ} (hm : 1 < (m : ℤ)) (x : ℤ) :
    ∃ i : Fin m, x ≡ (i.val : ℤ) [ZMOD (m : ℤ)] ∧ x % (m : ℤ) = (i.val : ℤ) := by
  have h₀ := Int.emod_nonneg x (show (m : ℤ) ≠ 0 by omega)
  have h₁ := Int.emod_lt_of_pos x (show (0 : ℤ) < m by omega)
  refine ⟨⟨(x % (m : ℤ)).toNat, by omega⟩, ?_, ?_⟩
  · change x % (m : ℤ) = ((x % (m : ℤ)).toNat : ℤ) % (m : ℤ)
    rw [Int.toNat_of_nonneg h₀, Int.emod_emod]
  · exact (Int.toNat_of_nonneg h₀).symm

private theorem tail_reduce {m : ℕ} {p d W B u v w : ℤ}
    (hm : 1 < (m : ℤ)) (h24 : (m : ℤ) ∣ 24) (hmd : (m : ℤ) ∣ d)
    (hp : p % 24 = 1) (hw : W ≡ w [ZMOD (m : ℤ)])
    (hd : d ∣ p + 6*u^2 - W*u*v + B*v^2) :
    ∃ i j k : Fin m, B % (m : ℤ) = (k.val : ℤ) ∧
      (1 + 6*(i.val : ℤ)^2 - w*i.val*j.val + k.val*(j.val : ℤ)^2) % (m : ℤ) = 0 := by
  obtain ⟨i,hi,_⟩ := tail_rep hm u
  obtain ⟨j,hj,_⟩ := tail_rep hm v
  obtain ⟨k,hk,hk'⟩ := tail_rep hm B
  have hp' : p ≡ 1 [ZMOD 24] := by change p % 24 = 1 % 24; omega
  have hz : p + 6*u^2 - W*u*v + B*v^2 ≡ 0 [ZMOD (m : ℤ)] := by
    rw [Int.modEq_iff_dvd, zero_sub]
    obtain ⟨t,ht⟩ := hmd.trans hd
    exact ⟨-t, by rw [ht, mul_neg]⟩
  have hsum := (((hp'.of_dvd h24).add ((hi.pow 2).mul_left 6)).sub
    ((hw.mul hi).mul hj)).add (hk.mul (hj.pow 2))
  refine ⟨i,j,k,hk',?_⟩
  exact Eq.trans (hsum.symm.trans hz) (Int.zero_emod _)

private theorem tail_mod_three {p d W b u v : ℤ} (hp : p % 24 = 1)
    (hmd : 3 ∣ d) (hw : 3 ∣ W) (hd : d ∣ p + 6*u^2 - W*u*v + b*v^2) :
    b % 3 = 2 := by
  have check : ∀ i j k : Fin 3,
      (1 + 6*(i.val : ℤ)^2 - 0*i.val*j.val + k.val*(j.val : ℤ)^2) % 3 = 0 →
      (k.val : ℤ) = 2 := by decide +kernel
  obtain ⟨i,j,k,hk,he⟩ := tail_reduce (m := 3) (w := 0) (by decide) (by decide)
    hmd hp (by change W % 3 = 0 % 3; omega) hd
  exact hk.trans (check i j k he)

private theorem tail_mod_four {p d W b u v : ℤ} (hp : p % 24 = 1)
    (hmd : 4 ∣ d) (hw : W % 4 = 2) (hd : d ∣ p + 6*u^2 - W*u*v + b*v^2) :
    b % 4 = 3 := by
  have check : ∀ i j k : Fin 4,
      (1 + 6*(i.val : ℤ)^2 - 2*i.val*j.val + k.val*(j.val : ℤ)^2) % 4 = 0 →
      (k.val : ℤ) = 3 := by decide +kernel
  obtain ⟨i,j,k,hk,he⟩ := tail_reduce (m := 4) (w := 2) (by decide) (by decide)
    hmd hp (by change W % 4 = 2 % 4; omega) hd
  exact hk.trans (check i j k he)

set_option maxHeartbeats 1000000 in
private theorem tail_mod_eight {p d b u v : ℤ} (hp : p % 24 = 1)
    (hmd : 8 ∣ d) (hd : d ∣ p + 6*u^2 - 4*u*v + b*v^2) :
    b % 8 = 5 ∨ b % 8 = 7 := by
  have check : ∀ i j k : Fin 8,
      (1 + 6*(i.val : ℤ)^2 - 4*i.val*j.val + k.val*(j.val : ℤ)^2) % 8 = 0 →
      (k.val : ℤ) = 5 ∨ (k.val : ℤ) = 7 := by decide +kernel
  obtain ⟨i,j,k,hk,he⟩ := tail_reduce (m := 8) (w := 4) (by decide) (by decide)
    hmd hp (Int.ModEq.refl _) hd
  change b % 8 = (k.val : ℤ) at hk
  rw [hk]
  exact check i j k he

/-- Strip the indicated 2- and 3-parts from each of the six nonzero
off-diagonal choices. All quotient congruences are modulo 24. -/
theorem tail_local {p d W b u v : ℤ} (hp : p % 24 = 1)
    (hD : d = 24*b - W^2) (hW : 1 ≤ W ∧ W ≤ 6)
    (hd : d ∣ p + 6*u^2 - W*u*v + b*v^2) :
    ((W = 1 ∨ W = 5) ∧ d % 24 = 23) ∨
    (W = 2 ∧ 4 ∣ d ∧ (d/4) % 24 = 17) ∨
    (W = 3 ∧ 3 ∣ d ∧ (d/3) % 24 = 13) ∨
    (W = 4 ∧ 8 ∣ d ∧ ((d/8) % 24 = 13 ∨ (d/8) % 24 = 19)) ∨
    (W = 6 ∧ 12 ∣ d ∧ (d/12) % 24 = 19) := by
  rcases show W = 1 ∨ W = 2 ∨ W = 3 ∨ W = 4 ∨ W = 5 ∨ W = 6 by omega
    with rfl | rfl | rfl | rfl | rfl | rfl
  · left
    omega
  · have := tail_mod_four hp (by omega : 4 ∣ d) (by decide : (2 : ℤ) % 4 = 2) hd
    right; left
    omega
  · have := tail_mod_three hp (by omega : 3 ∣ d) (by decide : (3 : ℤ) ∣ 3) hd
    right; right; left
    omega
  · have := tail_mod_eight hp (by omega) hd
    right; right; right; left
    omega
  · left
    omega
  · have := tail_mod_three hp (by omega : 3 ∣ d) (by decide : (3 : ℤ) ∣ 6) hd
    have := tail_mod_four hp (by omega : 4 ∣ d) (by decide : (6 : ℤ) % 4 = 2) hd
    right; right; right; right
    omega

end GrossCrossings.Directional
