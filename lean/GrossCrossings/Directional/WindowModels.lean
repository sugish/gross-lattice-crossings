import GrossCrossings.Directional.WindowTriangle

/-!
# Applying the two corrections via ranked order isomorphisms

The remaining geometric hypothesis is the type of the generated-space
poset in the two full-rank cases. The lower-rank part may have any shape.
-/

namespace GrossCrossings.Directional.WindowModels

open MeasureTheory Finset IncidenceAlgebra WindowInversion WindowMobius WindowTriangle

variable {P R : Type*}
  [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P] [DecidableEq P]
  [PartialOrder R] [OrderBot R] [LocallyFiniteOrder R] [DecidableEq R]

theorem bottom_mu (e : P ≃o R) (x : P) :
    mu ℤ (⊥ : R) (e x) = mu ℤ (⊥ : P) x := by
  let g := fun t : P => if ⊥ = t then (1 : ℤ) else 0
  have h : ∀ t, g t = ∑ y ∈ Iic t, mu ℤ (⊥ : P) y := by
    intro t
    rw [← Icc_bot, sum_Icc_mu_right]
  have h' : ∀ t, g t = ∑ y ∈ Iic t, mu ℤ (⊥ : R) (e y) := by
    intro t
    have hg : g t = if (⊥ : R) = e t then (1 : ℤ) else 0 := by
      unfold g
      rw [← e.map_bot]
      simp only [e.injective.eq_iff]
    rw [hg, ← sum_Icc_mu_right (𝕜 := ℤ) (⊥ : R) (e t), Icc_bot]
    symm
    refine sum_bij (fun y _ => e y) ?_ ?_ ?_ ?_
    · intro y hy
      simpa using hy
    · exact fun _ _ _ _ hxy => e.injective hxy
    · intro y hy
      obtain ⟨z, rfl⟩ := e.surjective y
      exact ⟨z, by simpa using hy, rfl⟩
    · intros
      rfl
  exact (moebius_inversion_bot _ _ h' x).trans (moebius_inversion_bot _ _ h x).symm

theorem bottom_weight [Fintype P] [Fintype R] (e : P ≃o R) (j : ℕ)
    (r : P → ℕ) (s : R → ℕ) (h : ∀ x, r x = s (e x)) :
    weight r j ⊥ = weight s j ⊥ := by
  unfold weight
  refine sum_bij (fun y _ => e y) ?_ ?_ ?_ ?_
  · intro y hy
    simpa only [mem_filter, mem_univ, true_and, h y] using hy
  · exact fun _ _ _ _ hxy => e.injective hxy
  · intro y hy
    obtain ⟨z, rfl⟩ := e.surjective y
    exact ⟨z, by simpa only [mem_filter, mem_univ, true_and, h z] using hy, rfl⟩
  · exact fun y _ => (bottom_mu e y).symm

def Ordinary (n : ℕ) (r : P → ℕ) : Prop :=
  ∃ e : P ≃o Finset (Fin n), ∀ x, r x = n - (e x).card

theorem ordinary_value [Fintype P] {n j : ℕ} {r : P → ℕ}
    (hj : 1 ≤ j) (hjn : j ≤ n) (h : Ordinary n r) :
    weight r j ⊥ = boolean n j := by
  obtain ⟨e, he⟩ := h
  rw [bottom_weight e j r (fun s => n - s.card) he]
  simpa using boolean_weight (ι := Fin n) hj (by simpa using hjn)

variable {D : Type*} [PartialOrder D] [BoundedOrder D] [DecidableEq D]

def WithTriangle (D : Type*) [PartialOrder D] [BoundedOrder D] [DecidableEq D]
    (n : ℕ) (r : P → ℕ) : Prop :=
  ∃ e : P ≃o (D × Finset (Fin (n-2))), ∀ x, r x = n - grade (e x)

variable [Nontrivial D] [LocallyFiniteOrder D] [Fintype D] [DecidableLE D]
    {A : Finset D}

theorem triangle_value [Fintype P]
    (hA : ∀ x, x ∈ A ↔ x ≠ ⊥ ∧ x ≠ ⊤)
    (hthree : A.card = 3) (hcov : ∀ x ∈ A, Icc ⊥ x = {⊥, x})
    {n j : ℕ} {r : P → ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) (hn : 2 ≤ n)
    (h : WithTriangle D n r) :
    weight r j ⊥ = exceptional n j := by
  obtain ⟨e, he⟩ := h
  rw [bottom_weight e j r (fun s => n - grade s) he]
  have hm : Fintype.card (Fin (n-2)) + 2 = n := by
    rw [Fintype.card_fin, Nat.sub_add_cancel hn]
  simpa only [hm] using
    product_weight (ι := Fin (n-2)) hA hthree hcov hj (by rw [hm]; exact hjn)

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {E F H : Set Ω} {n j : ℕ} {Q : Ω → Type*}
  [∀ ω, PartialOrder (Q ω)] [∀ ω, LocallyFiniteOrder (Q ω)]
  [∀ ω, DecidableEq (Q ω)] [∀ ω, Fintype (Q ω)] [∀ ω, OrderBot (Q ω)]

theorem probability
    (hA : ∀ x, x ∈ A ↔ x ≠ ⊥ ∧ x ≠ ⊤)
    (hthree : A.card = 3) (hcov : ∀ x ∈ A, Icc ⊥ x = {⊥, x})
    (r : ∀ ω, Q ω → ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) (hn : 2 ≤ n)
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hH : MeasurableSet H)
    (hHF : H ⊆ F)
    (hbound : ∀ ω x, r ω x ≤ n)
    (hunique : ∀ ω x, r ω x = n → x = ⊥)
    (hmem : ∀ ω, (ω ∈ E ↔ j ≤ r ω ⊥) ∧ (ω ∈ F ↔ r ω ⊥ = n))
    (ht : ∀ᵐ ω ∂ν, (ω ∈ F → ω ∉ H → Ordinary n (r ω)) ∧
      (ω ∈ H → WithTriangle D n (r ω))) :
    ν.real E = (∫ ω, lower n (fun w => layer (r w) j) ω ∂ν) + (-1 : ℝ) ^ (n - j) *
      (((n - 1).choose (j - 1) : ℝ) * ν.real F + ((n - 2).choose (j - 1) : ℝ) * ν.real H) := by
  apply rank_probability r hj hjn hn hE hF hH hHF hbound hunique hmem
  filter_upwards [ht] with ω h
  exact ⟨fun hf hh => ordinary_value hj hjn (h.1 hf hh),
    fun hh => triangle_value hA hthree hcov hj hjn hn (h.2 hh)⟩

end GrossCrossings.Directional.WindowModels
