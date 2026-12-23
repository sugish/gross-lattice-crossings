import GrossCrossings.Directional.SignFiberRepresentatives

/-!
# Counting sign rows with one pinned coordinate

Removing the chosen coordinate is a bijection onto arbitrary assignments
on its complement. The same bijection applies to the external coordinates
of a fiber as soon as an external pin exists.
-/

namespace GrossCrossings.Directional.SignFiberPins

open Finset SignFiberRepresentatives

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pins (o : ι) : Finset (ι → Bool) := univ.filter (fun σ => σ o = true)

theorem pins_nonempty (o : ι) : (pins o).Nonempty :=
  ⟨fun _ => true, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

/-- Delete the pin, inserting a positive sign there in the reverse map. -/
def erasePin (o : ι) : Normal o ≃ (↥({o} : Finset ι)ᶜ → Bool) where
  toFun σ i := σ.val i.val
  invFun τ := ⟨combine {o} τ (fun _ => true),
    combine_internal τ (fun _ => true) ⟨o, mem_singleton_self o⟩⟩
  left_inv σ := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ ({o} : Finset ι)
    · rw [mem_singleton] at h
      subst i
      exact (combine_internal (J := {o}) (fun j => σ.val j.val) (fun _ => true)
        ⟨o, mem_singleton_self o⟩).trans σ.property.symm
    · exact combine_external (J := {o}) (fun j => σ.val j.val) (fun _ => true)
        ⟨i, mem_compl.mpr h⟩
  right_inv τ := funext (combine_external τ (fun _ => true))

theorem card_pins (o : ι) : (pins o).card = 2 ^ ((univ : Finset ι).card - 1) := by
  have h := Fintype.card_congr (erasePin o)
  unfold Normal at h
  rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    card_compl, card_singleton] at h
  simpa only [pins, card_univ] using h

theorem card_external (J : Finset ι) (o : ↥Jᶜ) :
    (pins o).card = 2 ^ ((univ : Finset ι).card - J.card - 1) := by
  rw [card_pins, card_univ, Fintype.card_coe, card_compl, card_univ]

end GrossCrossings.Directional.SignFiberPins
