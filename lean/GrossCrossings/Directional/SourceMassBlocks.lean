import GrossCrossings.Directional.SourceMass
import GrossCrossings.Directional.SourceMassForms
import GrossCrossings.Directional.CriticalEnergyTail

/-!
# Lower bound for the actual grouped Fourier energy

All labels having the same determinant are retained before taking the
squared modulus. The sets B and V can be supersets of their block and
vector projections. Only the trivial graph term is multiplied by a
sum of reciprocal primes. The rest is bounded all at once, allowing
arbitrary square factors of D.
-/

namespace GrossCrossings.Directional.SourceMass

open Finset CriticalEnergy CriticalEnergy.Tail
open Diagonal (Vec forms)

noncomputable section

variable {D M U H L d k : ℕ} {A : ℝ}
  {S : Finset Label} {B : Finset Block} {V : Finset Vec} {w : Label → ℝ}

/-- Each block in the selected row obeys the same bounds. -/
def Row (B : Finset Block) (D M U H L : ℕ) : Prop :=
  ∀ c ∈ B, Regular c.1 c.2.1 c.2.2 D M U H L

private theorem self_eq (d : ℕ) (c : Block) (V : Finset Vec) :
    CrossCollisions.collisions V (residue d c) = (forms V c.1 c.2.1 c.2.2 d).card := by
  unfold CrossCollisions.collisions CrossCollisions.matchingPairs forms
  apply congrArg Finset.card
  refine filter_congr fun p _ => ?_
  exact eq_comm.trans Int.modEq_iff_dvd

/-- Different blocks have the same bound by Cauchy on residue classes. -/
theorem cross (hg : Row B D M U H L) (hD : Odd D)
    (hd : d ∈ D.divisors) (hL : 0 < L) (hV : Short V U)
    {c e : Block} (hc : c ∈ B) (he : e ∈ B) :
    (d : ℝ) * (CrossCollisions.matchingPairs V V (residue d c) (residue d e)).card ≤
      d * (2*(V.card : ℝ)) + D.divisors.card * sliceCost D M U H L := by
  have h := CrossCollisions.collision_cauchy V V (residue d c) (residue d e)
  rw [self_eq, self_eq] at h
  let X := (CrossCollisions.matchingPairs V V (residue d c) (residue d e)).card
  let Y := (forms V c.1 c.2.1 c.2.2 d).card
  let Z := (forms V e.1 e.2.1 e.2.2 d).card
  have h' : X ≤ Y ∨ X ≤ Z := by
    by_contra! hle
    exact (Nat.mul_lt_mul_of_lt_of_lt hle.1 hle.2).not_ge (by simpa only [sq] using h)
  rcases h' with h' | h'
  · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h') (Nat.cast_nonneg d)).trans
      (forms_bound (hg c hc) hD hd hL hV)
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h') (Nat.cast_nonneg d)).trans
    (forms_bound (hg e he) hD hd hL hV)

private def pack (z : Label) := (block z, vector z)

private theorem pack_injective : Function.Injective pack := by
  rintro ⟨a,b,u,x,y⟩ ⟨a',b',u',x',y'⟩ h
  simp [pack, block, vector] at h
  obtain ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩ := h
  rfl

/-- A weighted collision majorant for an arbitrary subset of a block
times vector support. The block-dependent weights can vary freely. -/
theorem collision_majorant (hB : ∀ i ∈ S, block i ∈ B)
    (hV : ∀ i ∈ S, vector i ∈ V) (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ A) :
    collisions D k S Label.form w ≤
      ∑ c ∈ B, ∑ e ∈ B, ((CrossCollisions.matchingPairs V V
        (residue (D/k) c) (residue (D/k) e)).card : ℝ) * A^2 := by
  let F (p q : Block × Vec) : ℝ :=
    if residue (D/k) p.1 p.2 = residue (D/k) q.1 q.2 then A^2 else 0
  have hF (p q : Block × Vec) : 0 ≤ F p q := by
    unfold F
    split <;> simp [sq_nonneg]
  have hs : S.image pack ⊆ B ×ˢ V := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨hB i hi, hV i hi⟩
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, F (pack i) (pack j) := by
      unfold collisions
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      split
      next h =>
        have he : residue (D/k) (block i) (vector i) = residue (D/k) (block j) (vector j) :=
          (ZMod.intCast_eq_intCast_iff i.form j.form (D/k)).mp h
        unfold F pack
        dsimp
        rw [if_pos he, sq]
        exact mul_le_mul (hw i hi).2 (hw j hj).2 (hw j hj).1
          ((hw i hi).1.trans (hw i hi).2)
      next => exact hF _ _
    _ = ∑ p ∈ S.image pack, ∑ q ∈ S.image pack, F p q := by
      rw [sum_image pack_injective.injOn]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_image pack_injective.injOn]
    _ ≤ ∑ p ∈ B ×ˢ V, ∑ q ∈ B ×ˢ V, F p q := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
        (fun p _ _ => sum_nonneg (fun q _ => hF p q)))
      exact sum_le_sum fun p _ => sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => hF p q)
    _ = _ := by
      simp only [sum_product]
      refine sum_congr rfl fun c _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      unfold CrossCollisions.matchingPairs
      rw [← nsmul_eq_mul, ← sum_const, sum_filter, sum_product]

theorem divisor_cost (hg : Row B D M U H L) (hD : Odd D)
    (hk : k ∈ D.divisors) (hL : 0 < L) (hs : Short V U)
    (hB : ∀ i ∈ S, block i ∈ B) (hV : ∀ i ∈ S, vector i ∈ V)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ A) :
    collisions D k S Label.form w / k ≤ (B.card:ℝ)^2 * A^2 *
      (2 * V.card * (1/(k:ℝ)) + D.divisors.card * sliceCost D M U H L / D) := by
  have hd := Nat.mem_divisors.mpr
    ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hk).1, (Nat.mem_divisors.mp hk).2⟩
  have h : ((D/k : ℕ) : ℝ) * collisions D k S Label.form w ≤
      (B.card:ℝ)^2 * A^2 * (((D/k : ℕ) : ℝ) * (2 * V.card) +
        D.divisors.card * sliceCost D M U H L) := by
    refine (mul_le_mul_of_nonneg_left (collision_majorant hB hV hw)
      (Nat.cast_nonneg (D/k))).trans ?_
    calc
      _ ≤ ∑ _c ∈ B, ∑ _e ∈ B, (((D/k : ℕ) : ℝ) * (2 * V.card) +
          D.divisors.card * sliceCost D M U H L) * A^2 := by
        rw [mul_sum]
        refine sum_le_sum fun c hc => ?_
        rw [mul_sum]
        refine sum_le_sum fun e he => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (cross hg hD hd hL hs hc he) (sq_nonneg A)
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
  have hp : 0 < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Nat.mem_divisors.mp hk).2
  have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hk).ne'
  rw [Nat.cast_div (Nat.mem_divisors.mp hk).1 hk₀] at h
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    _ = (D / (k : ℝ)) * collisions D k S Label.form w := by ring
    _ ≤ _ := h
    _ = _ := by field_simp

def reciprocal (D : ℕ) := ∑ p ∈ D.primeFactors, 1/(p:ℝ)

def loss (D M U H L m n : ℕ) (A : ℝ) :=
  (m:ℝ)^2 * A^2 * (2*n*reciprocal D +
    D.primeFactors.card * (D.divisors.card * sliceCost D M U H L / D))

/-- Actual unit-frequency energy, with no analytic estimates as inputs.
m is the number of blocks and n is the number of supported vectors. -/
theorem row_lower (hg : Row B D M U H L) (hD : Odd D)
    (hL : 0 < L) (hs : Short V U)
    (hB : ∀ i ∈ S, block i ∈ B) (hV : ∀ i ∈ S, vector i ∈ V)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ A) :
    (∑ i ∈ S, w i^2) - loss D M U H L B.card V.card A ≤
      unitWeight D S Label.form w := by
  have hD₀ : D ≠ 0 := by obtain ⟨x,hx⟩ := hD; omega
  let : NeZero D := ⟨hD₀⟩
  have ht := diagonal_le S Label.form w hD fun i hi => (hw i hi).1
  rw [sub_le_iff_le_add]
  refine ht.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ p ∈ D.primeFactors, (B.card:ℝ)^2 * A^2 *
        (2 * V.card * (1/(p:ℝ)) + D.divisors.card * sliceCost D M U H L / D) := by
      refine sum_le_sum fun p hp => ?_
      exact divisor_cost hg hD (Nat.mem_divisors.mpr
        ⟨Nat.dvd_of_mem_primeFactors hp, hD₀⟩) hL hs hB hV hw
    _ = _ := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      rfl

end
end GrossCrossings.Directional.SourceMass
