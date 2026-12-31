import Mathlib.Algebra.Group.Defs
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! Extend an operation of fixed arity by zero on lists of all other lengths. -/

namespace GrossCrossings.Directional.LensArity40

variable {A B : Type*} {t : ℕ}

/-- Track indices through a permutation, including lists with repeated entries. -/
private theorem match_indices {xs ys : List A} (h : xs.Perm ys) :
    ∃ e : Fin xs.length ≃ Fin ys.length, ∀ i, xs.get i = ys.get (e i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | @cons x xs ys _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨(finSuccEquiv xs.length).trans
      ((Equiv.optionCongr e).trans (finSuccEquiv ys.length).symm), ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp only [Equiv.trans_apply, finSuccEquiv_succ, Equiv.optionCongr_apply,
        Option.map_some, finSuccEquiv_symm_some]
      exact he j
  | swap x y xs =>
    let z : Fin (xs.length + 1) := 0
    refine ⟨Equiv.swap (0 : Fin (xs.length + 2)) z.succ, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Equiv.swap_apply_left]
      rfl
    · refine Fin.cases ?_ (fun k => ?_) j
      · rw [show (0 : Fin (xs.length + 1)) = z from rfl, Equiv.swap_apply_right]
        rfl
      · have hne : k.succ.succ ≠ z.succ := fun h => Fin.succ_ne_zero k (Fin.succ_inj.mp h)
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne]
        rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e, he⟩ := ih₁
    obtain ⟨d, hd⟩ := ih₂
    exact ⟨e.trans d, fun i => (he i).trans (hd (e i))⟩

variable [AddCommMonoid B] (ψ : (Fin t → A) → B)

def lift (xs : List A) : B :=
  if h : xs.length = t then ψ (xs.get ∘ (finCongr h).symm) else 0

@[simp] theorem lift_ofFn (f : Fin t → A) : lift ψ (List.ofFn f) = ψ f := by
  rw [lift, dif_pos (List.length_ofFn)]
  congr 1
  funext i
  simp

@[simp] theorem lift_replicate (a : A) :
    lift ψ (List.replicate t a) = ψ (fun _ => a) := by
  rw [← List.ofFn_const, lift_ofFn]

theorem lift_perm (hs : ∀ f (σ : Equiv.Perm (Fin t)), ψ (f ∘ σ) = ψ f)
    (xs ys : List A) (h : xs.Perm ys) : lift ψ xs = lift ψ ys := by
  by_cases hx : xs.length = t
  · have hy : ys.length = t := h.length_eq.symm.trans hx
    obtain ⟨e, he⟩ := match_indices h
    let σ := (finCongr hx).symm.trans (e.trans (finCongr hy))
    rw [lift, dif_pos hx, lift, dif_pos hy, ← hs (ys.get ∘ (finCongr hy).symm) σ]
    congr 1
    funext i
    simp only [Function.comp_apply, σ, Equiv.trans_apply, Equiv.symm_apply_apply, he]
  · have hy : ys.length ≠ t := fun h' => hx (h.length_eq.trans h')
    rw [lift, dif_neg hx, lift, dif_neg hy]

theorem lift_add [AddCommGroup A]
    (ha : ∀ f i a b, ψ (Function.update f i (a + b)) =
      ψ (Function.update f i a) + ψ (Function.update f i b))
    (u v : A) (xs : List A) :
    lift ψ ((u + v) :: xs) = lift ψ (u :: xs) + lift ψ (v :: xs) := by
  by_cases h : xs.length + 1 = t
  · subst t
    let f : Fin (xs.length + 1) → A := (u :: xs).get
    have hcons (a : A) : lift ψ (a :: xs) = ψ (Function.update f 0 a) := by
      rw [lift, dif_pos (show (a :: xs).length = xs.length + 1 from rfl)]
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Function.update_self]
        rfl
      · rw [Function.update_of_ne (Fin.succ_ne_zero j)]
        rfl
    rw [hcons, hcons, hcons, ha]
  · simp [lift, h]

#print axioms lift_ofFn
#print axioms lift_replicate
#print axioms lift_perm
#print axioms lift_add

end GrossCrossings.Directional.LensArity40
