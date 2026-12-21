import Mathlib

/-!
# Counting unit classes and sign assignments in the lower tail

The count here is over the finite space of a unit modulo 24 and one
Boolean per element of Q. The comparison with arithmetic residue
classes is a separate step. The counting proof exhibits the bijection
with arbitrary signs on the complement of the fixed coordinates.
-/

namespace LowerLaw
open scoped Classical

abbrev Outcome (Q : Finset ℕ) := (ZMod 24)ˣ × (↥Q → Bool)

/-- Outside the sample coordinates the test sees the default sign. -/
def extend (Q : Finset ℕ) (σ : ↥Q → Bool) (q : ℕ) : Bool :=
  if h : q ∈ Q then σ ⟨q,h⟩ else false

noncomputable def event (Q : Finset ℕ) (P : (ZMod 24)ˣ → (ℕ → Bool) → Prop) :
    Finset (Outcome Q) :=
  Finset.univ.filter (fun w : Outcome Q => P w.1 (extend Q w.2))

@[simp] theorem mem_event {Q : Finset ℕ} {P : (ZMod 24)ˣ → (ℕ → Bool) → Prop}
    {w : Outcome Q} : w ∈ event Q P ↔ P w.1 (extend Q w.2) := by
  simp [event]

noncomputable def sample (Q : Finset ℕ) (P : (ZMod 24)ˣ → (ℕ → Bool) → Prop) : ℝ :=
  ((event Q P).card : ℝ) / Fintype.card (Outcome Q)

theorem sample_congr (Q : Finset ℕ) {P R : (ZMod 24)ˣ → (ℕ → Bool) → Prop}
    (h : ∀ a e, P a e ↔ R a e) : sample Q P = sample Q R := by
  have hh : P = R := funext fun a => funext fun e => propext (h a e)
  rw [hh]

theorem sample_union (Q : Finset ℕ) (P R : (ZMod 24)ˣ → (ℕ → Bool) → Prop)
    (h : ∀ a e, ¬(P a e ∧ R a e)) :
    sample Q (fun a e => P a e ∨ R a e) = sample Q P + sample Q R := by
  have hu : event Q (fun a e => P a e ∨ R a e) = event Q P ∪ event Q R := by
    ext w
    simp only [mem_event, Finset.mem_union]
  have hd : Disjoint (event Q P) (event Q R) := by
    exact Finset.disjoint_left.mpr fun w hp hr =>
      h w.1 (extend Q w.2) ⟨mem_event.mp hp, mem_event.mp hr⟩
  unfold sample
  rw [hu, Finset.card_union_of_disjoint hd, Nat.cast_add, add_div]

/-- Fixing a unit class and all signs on S leaves precisely the
assignments on the complement. This also covers empty complements. -/
theorem event_card {Q S : Finset ℕ} (h : S ⊆ Q) (v : ℕ → Bool) (a : (ZMod 24)ˣ) :
    (event Q (fun r e => r = a ∧ ∀ q ∈ S, e q = v q)).card = 2^(Q \ S).card := by
  let restrictSigns : (↥Q → Bool) → (↥(Q \ S) → Bool) :=
    fun σ q => σ ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩
  let fill : (↥(Q \ S) → Bool) → (↥Q → Bool) :=
    fun τ q => if hq : q.1 ∈ S then v q.1 else τ ⟨q.1, Finset.mem_sdiff.mpr ⟨q.2,hq⟩⟩
  have hc : (Finset.univ : Finset (↥(Q \ S) → Bool)).card = 2^(Q \ S).card := by
    simp
  rw [← hc]
  refine Finset.card_bij' (fun w _ => restrictSigns w.2) (fun τ _ => (a, fill τ))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro τ _
    refine mem_event.mpr ⟨rfl, ?_⟩
    intro q hq
    simp [extend, h hq, fill, hq]
  · intro w hw
    obtain ⟨ha,hs⟩ := mem_event.mp hw
    refine Prod.ext ha.symm ?_
    funext q
    by_cases hq : q.1 ∈ S
    · simpa [extend, q.2, fill, hq] using (hs q.1 hq).symm
    · simp [restrictSigns, fill, hq]
  · intro τ _
    funext q
    simp [restrictSigns, fill, (Finset.mem_sdiff.mp q.2).2]

theorem outcome_card (Q : Finset ℕ) : Fintype.card (Outcome Q) = 8 * 2^Q.card := by
  have hu : Fintype.card (ZMod 24)ˣ = 8 := by
    rw [ZMod.card_units_eq_totient]
    decide +kernel
  simp [Outcome, hu]

/-- Probability of one prescribed unit and one sign pattern on S. -/
theorem cylinder_at {Q S : Finset ℕ} (h : S ⊆ Q) (v : ℕ → Bool) (a : (ZMod 24)ˣ) :
    sample Q (fun r e => r = a ∧ ∀ q ∈ S, e q = v q) = (1/2:ℝ)^(3 + S.card) := by
  rw [sample, event_card h v a, outcome_card]
  push_cast
  rw [← Finset.card_sdiff_add_card_eq_card h, pow_add, one_div, inv_pow, pow_add]
  field_simp
  <;> ring

theorem cylinder {Q S : Finset ℕ} (h : S ⊆ Q) (v : ℕ → Bool) :
    sample Q (fun a e => a = 1 ∧ ∀ q ∈ S, e q = v q) = (1/2:ℝ)^(3 + S.card) :=
  cylinder_at h v 1

end LowerLaw

#print axioms LowerLaw.sample_congr
#print axioms LowerLaw.sample_union
#print axioms LowerLaw.event_card
#print axioms LowerLaw.outcome_card
#print axioms LowerLaw.cylinder_at
#print axioms LowerLaw.cylinder
