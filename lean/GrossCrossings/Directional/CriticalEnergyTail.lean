import GrossCrossings.Directional.CriticalEnergyTailBlock
import GrossCrossings.Directional.CriticalEnergyTransfer

/-!
# Large divisors in the actual weighted energy

The factor 1600 is uniform in the divisor, the minor and the support.
U bounds the radius of the sum and difference box. In particular the
vector support may have radius U/2, and need not be invariant under signs.
-/

namespace GrossCrossings.Directional.CriticalEnergy.Tail

open Finset
open Diagonal (Vec)

noncomputable section

variable {D M U k : ℕ} {S : Finset Label} {B : Finset Block}
  {V W : Finset Vec} {A : ℝ} {w : Label → ℝ}

def block (z : Label) : Block := (z.a, z.b, z.u)

def vector (z : Label) : Vec := (z.x, z.y)

private def pack (z : Label) : Block × Vec := (block z, vector z)

private theorem pack_inj : Function.Injective pack := by
  rintro ⟨a,b,u,x,y⟩ ⟨a',b',u',x',y'⟩ h
  simp [pack, block, vector] at h
  obtain ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩ := h
  rfl

private theorem majorant (hB : ∀ i ∈ S, block i ∈ B)
    (hV : ∀ i ∈ S, vector i ∈ V)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ A) :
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
      rw [sum_image pack_inj.injOn]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_image pack_inj.injOn]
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

/-- The multiplicity enters quadratically, and one divisor factor
accounts for the possible splittings of a square difference. -/
def scale (D U : ℕ) (B : Finset Block) (A : ℝ) : ℝ :=
  1600 * D.divisors.card * (B.card : ℝ)^2 * U^2 * A^2

private theorem divisor_bound (hB : ∀ i ∈ S, block i ∈ B)
    (hV : ∀ i ∈ S, vector i ∈ V)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ A) (hg : ∀ c ∈ B, Good D M c)
    (hD : Odd D) (hU : 0 < U) (hb : Bounded W U) (hwidth : 2*M*U < D)
    (hk : k ∈ D.divisors) (hW : ∀ v ∈ V, ∀ t ∈ V, v-t ∈ W ∧ v+t ∈ W) :
    ((D/k : ℕ) : ℝ) * collisions D k S Label.form w ≤
      scale D U B A * (((D/k : ℕ) : ℝ) + U * (M : ℝ)) := by
  have hd := Nat.mem_divisors.mpr
    ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hk).1, (Nat.mem_divisors.mp hk).2⟩
  apply (mul_le_mul_of_nonneg_left (majorant hB hV hw) (Nat.cast_nonneg (D/k))).trans
  calc
    _ ≤ ∑ _c ∈ B, ∑ _e ∈ B, D.divisors.card *
        (1600 * (U : ℝ)^2 * (((D/k : ℕ) : ℝ) + U * (M : ℝ))) * A^2 := by
      rw [mul_sum]
      refine sum_le_sum fun c hc => ?_
      rw [mul_sum]
      refine sum_le_sum fun e he => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (cross_bound (hg c hc) (hg e he) hD hU hb hwidth hd hW) (sq_nonneg A)
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, scale]
      ring

/-- Half-width of the support. This leaves room for both v-v' and v+v'. -/
def narrow (S : Finset Label) (U : ℕ) : Prop :=
  ∀ z ∈ S, 2*|z.x| ≤ (U : ℤ) ∧ 2*|z.y| ≤ (U : ℤ)

/-- The bound holds for every divisor k, with no asymptotic inputs. -/
theorem tail_bound (hB : ∀ i ∈ S, block i ∈ B)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ A) (hg : ∀ c ∈ B, Good D M c)
    (hD : Odd D) (hU : 0 < U) (hb : narrow S U) (hwidth : 2*M*U < D)
    (hk : k ∈ D.divisors) :
    collisions D k S Label.form w / k ≤
      scale D U B A * (1 / (k : ℝ) + U * (M : ℝ) / D) := by
  let V := S.image vector
  let I := Icc (-(U : ℤ)) (U : ℤ)
  let W := I ×ˢ I
  have hW : Bounded W U := by
    intro v hv
    obtain ⟨x, y⟩ := mem_product.mp hv
    exact ⟨abs_le.mpr (mem_Icc.mp x), abs_le.mpr (mem_Icc.mp y)⟩
  have hv : ∀ v ∈ V, ∀ t ∈ V, v-t ∈ W ∧ v+t ∈ W := by
    intro v hv t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
    obtain ⟨hi₁, hi₂⟩ := hb i hi
    obtain ⟨hj₁, hj₂⟩ := hb j hj
    simp only [W, I, vector, mem_product, mem_Icc, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add]
    have bounds (x : ℤ) (hx : 2*|x| ≤ (U : ℤ)) :
        -(U : ℤ) ≤ 2*x ∧ 2*x ≤ (U : ℤ) := by
      have := le_abs_self x
      have := neg_le_abs x
      omega
    have ix := bounds _ hi₁
    have iy := bounds _ hi₂
    have jx := bounds _ hj₁
    have jy := bounds _ hj₂
    omega
  have h := divisor_bound hB (fun i hi => mem_image_of_mem vector hi) hw hg hD hU hW
    hwidth hk hv
  have hpos : 0 < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Nat.mem_divisors.mp hk).2
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hk).ne'
  rw [Nat.cast_div (Nat.mem_divisors.mp hk).1 hk0] at h
  apply (mul_le_mul_iff_right₀ hpos).mp
  calc
    _ = (D / (k : ℝ)) * collisions D k S Label.form w := by ring
    _ ≤ _ := h
    _ = _ := by field_simp

/-- The signed-graph comparison now needs only the small-divisor
collision estimate. The support, block and weight hypotheses are
pointwise data. The parameter t bounds UM/D on the chosen minors. -/
theorem concrete_transfer (P : Finset ℕ) (K : ℕ) (hK : 0 < K)
    (S : ℕ → Finset Label) (B : ℕ → Finset Block) (w : ℕ → Label → ℝ)
    (A E t : ℝ) (hP : ∀ D ∈ P, Odd D)
    (hB : ∀ D ∈ P, ∀ z ∈ S D, block z ∈ B D)
    (hg : ∀ D ∈ P, ∀ c ∈ B D, Good D M c)
    (hw : ∀ D ∈ P, ∀ z ∈ S D, 0 ≤ w D z ∧ w D z ≤ A)
    (hU : 0 < U) (hb : ∀ D ∈ P, narrow (S D) U)
    (hwidth : ∀ D ∈ P, 2*M*U < D)
    (ht : 0 ≤ t) (ht' : ∀ D ∈ P, U * (M : ℝ) / D ≤ t)
    (hs : ∀ k ∈ Icc 1 K, ∑ D ∈ P.filter (fun D => k ∣ D),
      (collisions D k (S D) Label.form (w D) - graphMass (S D) (w D) signedGraph) ≤ E) :
    (∑ D ∈ P, |unitWeight D (S D) Label.form (w D) -
      (D.totient : ℝ) / D * graphMass (S D) (w D) signedGraph|) ≤
      E * (∑ k ∈ Icc 1 K, 1 / (k : ℝ)) +
        (∑ D ∈ P, (D.divisors.card : ℝ) * scale D U (B D) A) * (1 / (K : ℝ) + t) := by
  have hscale (D : ℕ) : 0 ≤ scale D U (B D) A := by unfold scale; positivity
  refine full_transfer P K hK S (fun _ => Label.form) w (fun _ => signedGraph)
    (fun D => scale D U (B D) A) E t hP (fun D hD z hz => (hw D hD z hz).1)
    (fun _ _ _ _ _ _ h => form_eq_of_signedGraph h) (fun D _ => hscale D) ht hs ?_
  intro D hD k hk _
  apply (tail_bound (hB D hD) (hw D hD) (hg D hD) (hP D hD)
    hU (hb D hD) (hwidth D hD) hk).trans
  exact mul_le_mul_of_nonneg_left (add_le_add_right (ht' D hD) _) (hscale D)

end

end GrossCrossings.Directional.CriticalEnergy.Tail
