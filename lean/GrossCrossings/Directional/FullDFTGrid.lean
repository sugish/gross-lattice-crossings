import GrossCrossings.Directional.FullDFTGroup

/-!
# Identifying the parity-resolved source on the complete grid

All blocks of a fixed determinant are added in the complex coefficient.
We pass to its fourth moment only after this linear identity.
-/

noncomputable section

namespace GrossCrossings.Directional.FullDFT

open Finset
open CriticalEnergy (Label)
open CriticalEnergy.Tail (Block block vector)

def pack : Block × Vec ≃ Label where
  toFun p := ⟨p.1.1,p.1.2.1,p.1.2.2,p.2.1,p.2.2⟩
  invFun r := (block r,vector r)
  left_inv _ := rfl
  right_inv _ := rfl

def labels (B : Finset Block) (V : Finset Vec) : Finset Label :=
  (B ×ˢ V).map pack.toEmbedding

variable {B : Finset Block} {V : Finset Vec}

theorem mem_labels (r : Label) :
    r ∈ labels B V ↔ block r ∈ B ∧ vector r ∈ V := by
  rw [labels,mem_map]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact mem_product.mp hp
  · exact fun h => ⟨(block r,vector r),mem_product.mpr h,rfl⟩

theorem label_sum {M : Type*} [AddCommMonoid M] (B : Finset Block) (V : Finset Vec)
    (f : Label → M) :
    (∑ r ∈ labels B V, f r) = ∑ b ∈ B, ∑ v ∈ V, f (pack (b,v)) := by
  rw [labels,sum_map,sum_product]
  rfl

variable {D : ℕ} [NeZero D]

omit [NeZero D] in
private theorem two_inv (ho : Odd D) :
    ((↑((twoUnit ho)⁻¹)) : ZMod D) = (2 : ZMod D)⁻¹ := by
  apply (twoUnit ho).isUnit.mul_left_cancel
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one,twoUnit_val]
  simpa only [Nat.cast_two] using (ZMod.coe_mul_inv_eq_one 2 ho.coprime_two_left).symm

variable (S : ℕ → Finset Label) (w : ℕ → Label → ℝ)
  (B : Finset Block) (V : Finset Vec) (φ : Plane → ℝ) (ε : Parity) (U : ℝ)

/-- A support can include any vectors of weight zero. -/
theorem row_eq (ho : Odd D)
    (hS : ∀ r, r ∈ S D ↔ block r ∈ B ∧ vector r ∈ V)
    (hw : ∀ r ∈ S D, w D r = sample φ ε U (vector r))
    (hV : ∀ v ∉ V, sample φ ε U v = 0)
    (j : (ZMod D)ˣ) :
    CriticalEnergy.coefficient (S D) Label.form (w D) (j : ZMod D) =
      ∑ b ∈ B, source φ ε U b.1 b.2.1 b.2.2 ho j := by
  have hset : S D = labels B V := Finset.ext fun r => (hS r).trans (mem_labels r).symm
  have hz : ∀ v ∉ V, weight φ ε U v = 0 := fun v hv => by simp [weight,hV v hv]
  simp_rw [source_eq V ε ho hz]
  rw [CriticalEnergy.coefficient,CriticalEnergy.packet,hset,label_sum,div_eq_inv_mul]
  unfold coefficient
  rw [← mul_sum]
  congr 1
  refine sum_congr rfl fun b hb => sum_congr rfl fun v hv => ?_
  have hr : pack (b,v) ∈ S D := (hS _).mpr ⟨hb,hv⟩
  rw [hw _ hr,CriticalEnergy.phase,Units.val_mul,two_inv]
  change (sample φ ε U v : ℂ) * ZMod.stdAddChar ((2 : ZMod D)⁻¹ *
      quadratic D b.1 b.2.1 b.2.2 v * (j : ZMod D)) = _
  rw [mul_comm _ (j : ZMod D),← mul_assoc]
  rfl

/-- The source input to the partner-grid discrepancy bound. -/
theorem grid_fourth (ho : Odd D)
    (hS : ∀ r, r ∈ S D ↔ block r ∈ B ∧ vector r ∈ V)
    (hw : ∀ r ∈ S D, w D r = sample φ ε U (vector r))
    (hV : ∀ v ∉ V, sample φ ε U v = 0)
    {A : ℝ} (hb : ∀ b ∈ B,
      (∑ j : (ZMod D)ˣ, ‖source φ ε U b.1 b.2.1 b.2.2 ho j‖^4) * D ≤ A^2) :
    (∑ j : ZMod D, SourceMass.weight S w D j.val ^ 2) / (D : ℝ) ≤
      (A * (B.card : ℝ)^2)^2 := by
  rw [grid_eq]
  simp_rw [row_eq S w B V φ ε U ho hS hw hV]
  exact grouped B univ (fun b j => source φ ε U b.1 b.2.1 b.2.2 ho j)
    (Nat.cast_nonneg D) hb

end GrossCrossings.Directional.FullDFT
