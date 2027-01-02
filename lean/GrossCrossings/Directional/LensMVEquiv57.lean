import GrossCrossings.Directional.LensMVBase57

/-! # Equivalence of polynomial representatives

The zero polynomial, negation and addition give witnesses for the three
laws. Every coefficient equality is used only in its original window.
-/

namespace GrossCrossings.Directional.LensMV57

open Polynomial LensPoly56

theorem related_equivalence (p Q k : ℕ) : Equivalence (Related p Q k) := by
  constructor
  · intro U
    refine ⟨0, ?_, ?_, ?_⟩ <;> simp [Source, Agrees]
  · intro U V h
    obtain ⟨H, hs, hl, hr⟩ := h
    refine ⟨-H, ?_, ?_, ?_⟩
    · intro n hn
      rw [coeff_neg, hs n hn, neg_zero]
    · intro n hn ha hb
      rw [mul_neg, coeff_neg, ← hl n hn ha hb, ← coeff_neg, neg_sub]
    · intro n hn ha hb
      rw [mul_neg, mul_neg, coeff_neg, ← hr n hn ha hb, ← coeff_neg, neg_sub]
  · intro U V W h₁ h₂
    obtain ⟨H, hs, hl, hr⟩ := h₁
    obtain ⟨J, js, jl, jr⟩ := h₂
    refine ⟨H+J, ?_, ?_, ?_⟩
    · intro n hn
      rw [coeff_add, hs n hn, js n hn, add_zero]
    · intro n hn ha hb
      rw [mul_add, coeff_add, ← hl n hn ha hb, ← jl n hn ha hb,
        ← coeff_add, sub_add_sub_cancel]
    · intro n hn ha hb
      rw [mul_add, mul_add, neg_add, coeff_add, ← hr n hn ha hb, ← jr n hn ha hb,
        ← coeff_add, sub_add_sub_cancel]

def relations (p Q k : ℕ) : Setoid Pair :=
  ⟨Related p Q k, related_equivalence p Q k⟩

#print axioms related_equivalence
#print axioms relations

end GrossCrossings.Directional.LensMV57
