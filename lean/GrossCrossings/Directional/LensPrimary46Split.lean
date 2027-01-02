import GrossCrossings.Directional.LensPrimary46Piece
import GrossCrossings.Directional.LensPrimary46Separate

/-! # Primary expansion and cancellation

The geometric splitting into subsets and the cancellation inside a layer
use the same representatives. This keeps the two pure representatives
unchanged and requires no simultaneous choice of the swap homotopies.
-/

noncomputable section

namespace GrossCrossings.Directional.LensPrimary46

open LensSphere31 LensProductDomain43 LensBased44 LensAddition44 LensRay46Frame
open Filter Topology

variable {p N n : ℕ} [Fintype (C p)] (a : ListData p N n true) (b : ListData p N n false)

theorem expand (hd : 2*n+1 < 4*n) {z : Primary p N n} (hz : IsProduct a b z)
    (F : Finset (Fin n) → Primary p N n) (hf : ∀ I, Piece a b z I (F I)) :
    letI := addition p N (2*n) n (2*n-2) hd
    cls z = ∑ I, cls (F I) := by
  let _ := addition p N (2*n) n (2*n-2) hd
  have hu (x) I J (h : (F I).val x = (0,1)) (h' : (F J).val x = (0,1)) :=
    unique a b (((hf I).1 x).mp h) (((hf J).1 x).mp h')
  obtain ⟨u,hc,hN,hE⟩ := sum_germs hd F hu
  have h₁ x : z.val x = (0,1) ↔ u.val x = (0,1) := by
    rw [hz.1,product_zero,hN]
    exact exists_congr fun I => ((hf I).1 x).symm
  have h₂ : {x | z.val x = (0,1)}.Countable :=
    (product_finite a b).countable.mono (fun x hx => (hz.1 x).mp hx)
  refine (cls_eq_iff.mpr (LensRay46Frame.compare z u h₁ h₂ ?_)).trans hc
  intro x hx
  obtain ⟨I,hI⟩ := (product_zero a b x).mp ((hz.1 x).mp hx)
  exact ((hf I).2 x hI).congr (.of_eq rfl) (hE I x (((hf I).1 x).mpr hI)).symm

/-- The full and empty subsets may be represented by the actual pullbacks.
No identity between any classes or transfer relation is assumed. -/
theorem split [NeZero p] {e : ℕ} (hp : p.Prime) (hn : n = p^e) (hd : 2*n+3 < 4*n)
    (hP : Phases p N n) {z X Y : Primary p N n} (hz : IsProduct a b z)
    (hX : Piece a b z Finset.univ X) (hY : Piece a b z ∅ Y) :
    letI := addition p N (2*n) n (2*n-2) (by omega)
    cls z = cls X + cls Y := by
  classical
  let _ := addition p N (2*n) n (2*n-2) (by omega)
  have all (j : ℕ) : ∃ u : Primary p N n, 0 < j → j < n →
      p • cls u = 0 ∧
      ∀ I : Finset (Fin n), I.card = j → ∃ v : Primary p N n, Piece a b z I v ∧ cls v = cls u := by
    by_cases h : 0 < j ∧ j < n
    · obtain ⟨u,hu⟩ := mixed_layer a b hz hP hd j h.1 h.2
      exact ⟨u,fun _ _ => hu⟩
    exact ⟨X,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose u hu using all
  have pieces (I : Finset (Fin n)) : ∃ v : Primary p N n, Piece a b z I v ∧
      (I.card = n → v = X) ∧ (I.card = 0 → v = Y) ∧
      (0 < I.card → I.card < n → cls v = cls (u I.card)) := by
    by_cases h : I.card = n
    · have h' : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using h)
      exact ⟨X,h' ▸ hX,fun _ => rfl,fun h₀ => by omega,fun _ hlt => by omega⟩
    by_cases h₀ : I.card = 0
    · exact ⟨Y,(Finset.card_eq_zero.mp h₀) ▸ hY,fun hx => (h hx).elim,fun _ => rfl,
        fun hx => by omega⟩
    have hlt : I.card < n := lt_of_le_of_ne (by simpa using Finset.card_le_univ I) h
    obtain ⟨v,hv,he⟩ := (hu I.card (by omega) hlt).2 I rfl
    exact ⟨v,hv,fun hx => (h hx).elim,fun hx => (h₀ hx).elim,fun _ _ => he⟩
  choose F hF h₁ h₂ h₃ using pieces
  exact LensCancel40.primary hp hn (fun I => cls (F I)) (fun j => cls (u j))
    (expand a b (by omega) hz F hF) (congrArg cls (h₁ _ (by simp)))
    (congrArg cls (h₂ _ rfl)) h₃ (fun j hj hjn => (hu j hj hjn).1)

#print axioms expand
#print axioms split

end GrossCrossings.Directional.LensPrimary46
