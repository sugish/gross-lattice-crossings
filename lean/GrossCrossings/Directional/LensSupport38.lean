import GrossCrossings.Directional.LensCost37
import Mathlib.Data.List.Forall2

/-!
# From simultaneous pointwise support to the dimension bounds

For one product, choose a demand triple for each entry. A point z of the
parameter space of the diagonal supplies the list eval z of actual left
and right cell dimensions. Every slot must meet all three demands at that
same point. The witness may depend on the choices of representatives.

Use `fit_of_support h` for the final argument of `LensCost37.vanish` when
`h : Supported cost Ψ (p^d) n w eval`. If the dimension budget is known
everywhere on the diagonal, use `fit_of_diagonal eval budget witness`.
The existence of such an evaluation and witnesses is a geometric input.
-/

namespace GrossCrossings.Directional.LensSupport38

open LensCost37

variable {A B Z : Type*} {Q n w : ℕ} {cost : A → ℕ → ℕ → ℕ → Prop}

/-- A list of demands in the same order as the entries of the product. -/
def Live (cost : A → ℕ → ℕ → ℕ → Prop) (xs : List A) (ds : List (ℕ × ℕ × ℕ)) : Prop :=
  List.Forall₂ (fun x d => cost x d.1 d.2.1 d.2.2) xs ds

/-- Each left/right dimension pair meets the corresponding demand triple. -/
def Meets (ds : List (ℕ × ℕ × ℕ)) (es : List (ℕ × ℕ)) : Prop :=
  List.Forall₂ (fun d e => d.1 ≤ e.1 ∧ d.2.1 ≤ e.2 ∧ d.2.2 ≤ e.1 + e.2) ds es

def Budget (Q n w : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  (es.map Prod.fst).sum < Q * n ∧ (es.map Prod.snd).sum < Q * n ∧
    (es.map Prod.fst).sum + (es.map Prod.snd).sum ≤ (2 * Q - 1) * n + w

def Supported [AddCommMonoid B] (cost : A → ℕ → ℕ → ℕ → Prop) (Ψ : List A → B)
    (Q n w : ℕ) (eval : Z → List (ℕ × ℕ)) : Prop :=
  ∀ xs ds, xs.length = 2 * Q - 1 → Live cost xs ds → Ψ xs ≠ 0 →
    ∃ z : Z, Meets ds (eval z) ∧ Budget Q n w (eval z)

/-- Recover the individual representative choices before applying support. -/
theorem demands {xs : List A} {i j k : ℕ} (h : Bill cost xs i j k) :
    ∃ ds : List (ℕ × ℕ × ℕ), Live cost xs ds ∧
      i = (ds.map Prod.fst).sum ∧ j = (ds.map (fun d => d.2.1)).sum ∧
      k = (ds.map (fun d => d.2.2)).sum := by
  induction h with
  | nil => exact ⟨[], .nil, rfl, rfl, rfl⟩
  | @cons x xs a b c i j k hx _ ih =>
    obtain ⟨ds, hd, hi, hj, hk⟩ := ih
    refine ⟨(a, b, c) :: ds, .cons hx hd, ?_⟩
    simp only [List.map_cons, List.sum_cons, hi, hj, hk, and_self]

/-- Sum three separate slot inequalities. The third compares the total
demand with the combined dimension, independently of the first two. -/
theorem sums {ds : List (ℕ × ℕ × ℕ)} {es : List (ℕ × ℕ)} (h : Meets ds es) :
    (ds.map Prod.fst).sum ≤ (es.map Prod.fst).sum ∧
    (ds.map (fun d => d.2.1)).sum ≤ (es.map Prod.snd).sum ∧
    (ds.map (fun d => d.2.2)).sum ≤ (es.map Prod.fst).sum + (es.map Prod.snd).sum := by
  unfold Meets at h
  induction h with
  | nil => simp
  | cons hx _ ih =>
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨ha, hb, hc⟩ := hx
    obtain ⟨hi, hj, hk⟩ := ih
    exact ⟨Nat.add_le_add ha hi, Nat.add_le_add hb hj, by omega⟩

variable [AddCommMonoid B] {Ψ : List A → B}

theorem fit_of_support {eval : Z → List (ℕ × ℕ)}
    (h : Supported cost Ψ Q n w eval) : Fits cost Ψ Q n w := by
  intro xs i j k hlen hbill hne
  obtain ⟨ds, hd, rfl, rfl, rfl⟩ := demands hbill
  obtain ⟨z, hm, hl, hr, ht⟩ := h xs ds hlen hd hne
  obtain ⟨ha, hb, hc⟩ := sums hm
  exact ⟨ha.trans_lt hl, hb.trans_lt hr, hc.trans ht⟩

theorem fit_of_diagonal (eval : Z → List (ℕ × ℕ))
    (budget : ∀ z, Budget Q n w (eval z))
    (witness : ∀ xs ds, xs.length = 2 * Q - 1 → Live cost xs ds → Ψ xs ≠ 0 →
      ∃ z : Z, Meets ds (eval z)) : Fits cost Ψ Q n w := by
  apply fit_of_support (eval := eval)
  intro xs ds hlen hd hne
  obtain ⟨z, hz⟩ := witness xs ds hlen hd hne
  exact ⟨z, hz, budget z⟩

#print axioms fit_of_support
#print axioms fit_of_diagonal

end GrossCrossings.Directional.LensSupport38
