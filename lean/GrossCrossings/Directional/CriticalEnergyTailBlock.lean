import GrossCrossings.Directional.CriticalEnergyTailKernel
import GrossCrossings.Directional.CrossCollisions

/-!
# Self-collisions and cross-collisions for concrete binary blocks

All divisors are allowed, including those sharing factors with their
cofactors. A primitive block of odd determinant supplies the needed
linear coordinate by CRT.
-/

namespace GrossCrossings.Directional.CriticalEnergy.Tail

open Finset Diagonal ReturnArithmetic

variable {a b u i j : ℤ} {D M U d : ℕ} {V W : Finset Vec}

private theorem kernel_pair (hm : minor a b u = D)
    (hc : IsCoprime (D : ℤ) (form a b u i j))
    (hM : |a| ≤ (M : ℤ) ∧ |b| ≤ (M : ℤ) ∧ |u| ≤ (M : ℤ))
    (hU : 0 < U) (hb : Bounded W U) (hwidth : 2*M*U < D)
    (hd : d ∈ D.divisors) {r : ℕ} (hr : r ∈ d.divisors) :
    (d : ℝ) * (kernel W (coordinate a b u i j) r).card *
        (kernel W (coordinate a b u i j) (d/r)).card ≤
      1600 * (U : ℝ)^2 * (d + U * (M : ℝ)) := by
  let s := coordinate a b u i j
  have hunit : IsCoprime (D : ℤ) (linear (b*i-u*j) (a*j-u*i) (i,j)) := by
    rw [show linear (b*i-u*j) (a*j-u*i) (i,j) = form a b u i j by simp [linear, form]; ring]
    exact hc
  have h₁ (k : ℕ) (hk : k ∈ D.divisors) :
      ((kernel W s k).card : ℝ) * k ≤ 20*((U : ℝ)^2 + U*(k : ℝ)) := by
    have h : (kernel W s k).card * k ≤ 20*(U^2+U*k) := by
      apply (kernel_scaled (centered hb) (by omega) hunit hk).trans
      linarith only [Nat.zero_le (U^2), Nat.zero_le (U*k)]
    exact_mod_cast h
  have h₂ (k : ℕ) (hk : k ∈ D.divisors) :
      ((kernel W s k).card : ℝ) * k ≤ 20*((k : ℝ) + U*(M : ℝ)) := by
    exact_mod_cast complementary_kernel hm hc hk hM hb hwidth
  have lift (k : ℕ) (hk : k ∣ d) : k ∈ D.divisors :=
    Nat.mem_divisors.mpr ⟨hk.trans (Nat.mem_divisors.mp hd).1, (Nat.mem_divisors.mp hd).2⟩
  have hr' := lift r (Nat.mem_divisors.mp hr).1
  have hq' := lift (d/r) (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hr).1)
  have he : (r : ℝ) * ((d/r : ℕ) : ℝ) = d := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hr).1
  have hp (k : ℕ) (hk : k ∈ D.divisors) : 1 ≤ (k : ℝ) := by
    exact_mod_cast (show 1 ≤ k from Nat.pos_of_mem_divisors hk)
  have h := refined_product (by positivity) (by positivity) (by norm_num) (by positivity)
    (by positivity) (hp r hr') (hp (d/r) hq') he
    (h₁ r hr') (h₁ (d/r) hq') (h₂ r hr') (h₂ (d/r) hq')
  norm_num at h
  exact h

/-- Sharp dependence on d for a single primitive binary block. -/
theorem forms_bound (hm : minor a b u = D)
    (hc : BlockUnit.Primitive a b u) (hD : Odd D)
    (hM : |a| ≤ (M : ℤ) ∧ |b| ≤ (M : ℤ) ∧ |u| ≤ (M : ℤ))
    (hU : 0 < U) (hb : Bounded W U) (hwidth : 2*M*U < D)
    (hd : d ∈ D.divisors) (hW : ∀ v ∈ V, ∀ w ∈ V, v-w ∈ W ∧ v+w ∈ W) :
    (d : ℝ) * (forms V a b u d).card ≤
      D.divisors.card * (1600 * (U : ℝ)^2 * (d + U * (M : ℝ))) := by
  obtain ⟨i, j, hunit⟩ := BlockUnit.exists_unit hc hD
  have hdm : (d : ℤ) ∣ minor a b u := by rw [hm]; exact_mod_cast (Nat.mem_divisors.mp hd).1
  let s := coordinate a b u i j
  have hcard := (card_le_card (form_subset hdm i j)).trans
    (collision_bound (Nat.pos_of_mem_divisors hd) V W s hW)
  have hsub : d.divisors ⊆ D.divisors := by
    intro r hr
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hr).1.trans (Nat.mem_divisors.mp hd).1,
      (Nat.mem_divisors.mp hd).2⟩
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (Nat.cast_nonneg d : (0:ℝ) ≤ d)).trans
  rw [Nat.cast_sum, mul_sum]
  calc
    _ ≤ ∑ _r ∈ d.divisors, 1600 * (U : ℝ)^2 * (d + U * (M : ℝ)) := by
      refine sum_le_sum fun r hr => ?_
      rw [Nat.cast_mul, ← mul_assoc]
      exact kernel_pair hm hunit hM hU hb hwidth hd hr
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (by positivity)

abbrev Block := ℤ × ℤ × ℤ

def residue (d : ℕ) (c : Block) (v : Vec) : ℤ :=
  form c.1 c.2.1 c.2.2 v.1 v.2 % (d : ℤ)

def Good (D M : ℕ) (c : Block) : Prop :=
  minor c.1 c.2.1 c.2.2 = D ∧ BlockUnit.Primitive c.1 c.2.1 c.2.2 ∧
    |c.1| ≤ (M : ℤ) ∧ |c.2.1| ≤ (M : ℤ) ∧ |c.2.2| ≤ (M : ℤ)

private theorem self_eq (d : ℕ) (c : Block) (V : Finset Vec) :
    CrossCollisions.collisions V (residue d c) = (forms V c.1 c.2.1 c.2.2 d).card := by
  unfold CrossCollisions.collisions CrossCollisions.matchingPairs forms
  apply congrArg Finset.card
  refine filter_congr fun p _ => ?_
  exact eq_comm.trans Int.modEq_iff_dvd

/-- Cauchy applied to whole residue fibres, so no change of the
quadratic form across different blocks has to be inverted. -/
theorem cross_bound {c e : Block} (hc : Good D M c) (he : Good D M e)
    (hD : Odd D) (hU : 0 < U) (hb : Bounded W U) (hwidth : 2*M*U < D)
    (hd : d ∈ D.divisors) (hW : ∀ v ∈ V, ∀ w ∈ V, v-w ∈ W ∧ v+w ∈ W) :
    (d : ℝ) * (CrossCollisions.matchingPairs V V (residue d c) (residue d e)).card ≤
      D.divisors.card * (1600 * (U : ℝ)^2 * (d + U * (M : ℝ))) := by
  have h := CrossCollisions.collision_cauchy V V (residue d c) (residue d e)
  rw [self_eq, self_eq] at h
  have h₁ := forms_bound hc.1 hc.2.1 hD hc.2.2 hU hb hwidth hd hW
  have h₂ := forms_bound he.1 he.2.1 hD he.2.2 hU hb hwidth hd hW
  let X := (CrossCollisions.matchingPairs V V (residue d c) (residue d e)).card
  let Y := (forms V c.1 c.2.1 c.2.2 d).card
  let Z := (forms V e.1 e.2.1 e.2.2 d).card
  have h' : X ≤ Y ∨ X ≤ Z := by
    by_contra! hle
    have hlt := Nat.mul_lt_mul_of_lt_of_lt hle.1 hle.2
    exact hlt.not_ge (by simpa only [sq] using h)
  exact h'.elim (fun hx => (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx)
    (Nat.cast_nonneg d)).trans h₁) (fun hx => (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hx) (Nat.cast_nonneg d)).trans h₂)

end GrossCrossings.Directional.CriticalEnergy.Tail
