import GrossCrossings.Directional.FrobeniusWitness

/-!
# Coordinate reflection of primitive samples

Folding each coordinate into the upper half preserves the sample and
costs at most two choices per coordinate in any nonnegative sum.
-/

open Finset
open GrossCrossings.Directional.FrobeniusWitness

namespace GrossCrossings.Directional.FrobeniusReflection

variable {ι : Type*}

def reflect (q : ℕ) (a : ι → ℕ) (i : ι) : ℕ := max (a i) (q - a i)

theorem half_le (q : ℕ) (a : ι → ℕ) (i : ι) : q ≤ 2 * reflect q a i := by
  unfold reflect
  omega

variable [Fintype ι] {q : ℕ} {a : ι → ℕ}

theorem reflect_mem (ha : a ∈ sample ι q) : reflect q a ∈ sample ι q := by
  obtain ⟨hb, hp⟩ := mem_sample.mp ha
  apply mem_sample.mpr
  constructor
  · intro i
    specialize hb i
    unfold reflect
    omega
  · intro d hd h
    apply hp d hd
    intro i
    specialize h i
    unfold reflect at h
    rcases le_total (q - a i) (a i) with hi | hi
    · rwa [max_eq_left hi] at h
    · rw [max_eq_right hi] at h
      simpa only [Nat.sub_sub_self (hb i).2] using Nat.dvd_sub hd h

private def tag (q : ℕ) (a : ι → ℕ) : (ι → Bool) × (ι → ℕ) :=
  (fun i => decide (a i < q - a i), reflect q a)

omit [Fintype ι] in
private theorem tag_inj (q : ℕ) : Function.Injective (tag (ι := ι) q) := by
  intro a b hab
  have ht := congrArg Prod.fst hab
  have hr := congrArg Prod.snd hab
  funext i
  have hi : decide (a i < q - a i) = decide (b i < q - b i) := congrFun ht i
  have hj : max (a i) (q - a i) = max (b i) (q - b i) := congrFun hr i
  simp only [decide_eq_decide] at hi
  omega

/-- Summing after reflection loses at most the number of possible sign choices. -/
theorem sum_reflect (q : ℕ) (W : (ι → ℕ) → ℝ) (hW : ∀ a ∈ sample ι q, 0 ≤ W a) :
    ∑ a ∈ sample ι q, W (reflect q a) ≤
      (2 : ℝ) ^ Fintype.card ι * ∑ a ∈ sample ι q, W a := by
  classical
  let S := sample ι q
  let T := (univ : Finset (ι → Bool)) ×ˢ S
  have hs : S.image (tag q) ⊆ T := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_univ _, reflect_mem ha⟩
  calc
    _ = ∑ z ∈ S.image (tag q), W z.2 := by rw [sum_image (tag_inj q).injOn]; rfl
    _ ≤ ∑ z ∈ T, W z.2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ hz _ => hW _ (mem_product.mp hz).2)
    _ = _ := by
      unfold T S
      rw [sum_product]
      simp [nsmul_eq_mul]

end GrossCrossings.Directional.FrobeniusReflection
