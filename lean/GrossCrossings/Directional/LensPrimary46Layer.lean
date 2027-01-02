import GrossCrossings.Directional.LensMixedTorsion44
import GrossCrossings.Directional.LensPrimary46Match

/-! # A whole mixed layer in a single relative homotopy class

The frame and the characters are fixed by the layer. An entry in slot
i may be drawn from any column j of its colour. The hypotheses on zeros
are only needed for selections injective within each colour.
-/

noncomputable section

namespace GrossCrossings.Directional.LensPrimary46

open LensSphere31 LensProductDomain43 LensJoinDim41 LensPrimarySwap43
open LensMixed44 LensBased44 LensAddition44

structure Layer (p N k n s : ℕ) [Fintype (C p)] (A : Finset (Fin n)) where
  hsk : s < k
  v : B p N k → Fin n → Fin n → ℂ
  cont : ∀ i j, Continuous fun x => v x i j
  ρ : B p N k → ℝ
  hr : Continuous ρ
  hp : ∀ x, 0 ≤ ρ x
  hz : ∀ x, ρ x = 0 ↔ x ∈ lower p N k s
  U : Frame (lower p N k s) n
  hU : Continuous (fun z : ↥((lower p N k s)ᶜ : Set (B p N k)) × E n => U z.1 z.2)
  χL : C p → Fin n → ℂ
  χR : C p → Fin n → ℂ
  hrL : ∀ (g : C p) x, ρ (g • x) = ρ x
  hrR : ∀ g x, ρ (right g x) = ρ x
  haL : ∀ (g : C p) x i j, v (g • x) i j = χL g i * v x i j
  haR : ∀ g x i j, v (right g x) i j = χR g i * v x i j
  hUL : ∀ g, Cancels U (fun x => g • x) (χL g)
  hUR : ∀ g, Cancels U (right g) (χR g)
  hne : ∀ f, Distinct A f → ∀ x, dim x.val.1.val + dim x.val.2.val < k →
    (fun i => v x i (f i)) ≠ 0
  hfin : ∀ f, Distinct A f → ∀ i,
    {x | x ∈ lower p N k s ∧ ∀ j, j ≠ i → v x j (f j) = 0}.Finite

variable {p N k n s : ℕ} [Fintype (C p)] {A : Finset (Fin n)}

namespace Layer

variable (D : Layer p N k n s A)

def vec (f : Fin n → Fin n) (x : B p N k) : Fin n → ℂ := fun i => D.v x i (f i)

theorem continuous_vec (f : Fin n → Fin n) : Continuous (D.vec f) :=
  continuous_pi fun i => D.cont i (f i)

theorem avoids (f : Fin n → Fin n) (hf : Distinct A f) :
    ∀ x ∈ lower p N k s, D.vec f x ≠ 0 :=
  fun x hx => D.hne f hf x (lt_of_le_of_lt hx D.hsk)

def term (f : Fin n → Fin n) (hf : Distinct A f) : Rep p N k n s where
  val := rep s D.ρ D.U (D.vec f)
  cont := continuous_scalar D.hr D.hp D.hz D.hU continuous_id (D.continuous_vec f) (D.avoids f hf)
  unit := fun x => scalar_unit D.hp D.hz x _
  left := fun g => rep_invariant D.hz (D.hrL g) (fun x j => D.haL g x j (f j)) (D.hUL g)
  rightInv := fun g => rep_invariant D.hz (D.hrR g) (fun x j => D.haR g x j (f j)) (D.hUR g)
  low := fun x hx => scalar_mem (show x ∈ lower p N k s from hx) _

theorem change_slot {i : Fin n} {f g : Fin n → Fin n} (hf : Distinct A f) (hg : Distinct A g)
    (h : ∀ j, j ≠ i → f j = g j) : Rel (D.term f hf) (D.term g hg) := by
  have hfixed : ∀ x j, j ≠ i → D.vec f x j = D.vec g x j := by
    intro x j hj
    simp only [vec, h j hj]
  obtain ⟨c,hc,h₀,h₁,hu,hs,_⟩ := relative_swap (D.continuous_vec f) (D.continuous_vec g)
    (D.avoids f hf) (D.avoids g hg) hfixed (D.hfin f hf i) D.hr D.hp D.hz D.hU
  refine ⟨_,hc,hu,?_,?_,h₀,h₁,fun x hx t => (hs x t).mpr hx⟩
  · intro a x t
    have hA : x ∈ lower p N k s ↔ a • x ∈ lower p N k s := by
      rw [← D.hz, ← D.hz, D.hrL]
    exact scalar_swap_invariant (a := D.vec f) (b := D.vec g) c i hA (D.hrL a x)
      (fun j => D.haL a x j (f j)) (fun j => D.haL a x j (g j)) (D.hUL a x) t
  · intro a x t
    have hA : x ∈ lower p N k s ↔ right a x ∈ lower p N k s := by
      rw [← D.hz, ← D.hz, D.hrR]
    exact scalar_swap_invariant (a := D.vec f) (b := D.vec g) c i hA (D.hrR a x)
      (fun j => D.haR a x j (f j)) (fun j => D.haR a x j (g j)) (D.hUR a x) t

theorem aligned (f : Fin n → Fin n) (hf : Distinct A f)
    (h : ∀ S, Distinct A (restore f S)) : Rel (D.term f hf) (D.term id (id_distinct A)) := by
  have step (S : Finset (Fin n)) : Rel (D.term f hf) (D.term (restore f S) (h S)) := by
    induction S using Finset.induction_on with
    | empty => simpa only [restore_empty] using (Rel.refl (D.term f hf))
    | @insert i S _ ih =>
      refine ih.trans (D.change_slot (i := i) _ _ ?_)
      intro j hj
      simp only [restore, Finset.mem_insert, hj, false_or]
  simpa only [restore_univ] using step Finset.univ

theorem torsion [NeZero p] (hd : k+3 < 4*n) {i : Fin n} (hi : ∀ g, D.χR g i = 1) :
    letI := addition p N k n s (by omega)
    p • cls (D.term id (id_distinct A)) = 0 := by
  obtain ⟨f,hf,h⟩ := LensMixedTorsion44.mixed D.hsk hd (D.continuous_vec id)
    (D.hne id (id_distinct A)) (D.hfin id (id_distinct A) i) D.hr D.hp D.hz D.hU
    D.χL D.χR hi D.hrL D.hrR (fun g x j => D.haL g x j j) (fun g x j => D.haR g x j j)
    D.hUL D.hUR
  have he : f = D.term id (id_distinct A) := by
    cases f
    cases hf
    rfl
  exact he ▸ h

end Layer

#print axioms Layer.change_slot
#print axioms Layer.aligned
#print axioms Layer.torsion

end GrossCrossings.Directional.LensPrimary46
