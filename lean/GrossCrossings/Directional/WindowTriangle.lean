import GrossCrossings.Directional.WindowInversion

/-!
# The exceptional full-rank term

This uses the reverse inclusion order as in WindowInversion.
The hypotheses on D say it has a bottom and top with three elements
between them, each covering the bottom. No Möbius values are assumed.
-/

namespace GrossCrossings.Directional.WindowTriangle

open Finset IncidenceAlgebra WindowMobius WindowInversion

variable {D : Type*} [PartialOrder D] [BoundedOrder D] [Nontrivial D]
  [LocallyFiniteOrder D] [DecidableEq D] [Fintype D]
  {A : Finset D}

def codim (x : D) : ℕ := if x = ⊥ then 0 else if x = ⊤ then 2 else 1

omit [LocallyFiniteOrder D] in
private theorem split_sum (hA : ∀ x, x ∈ A ↔ x ≠ ⊥ ∧ x ≠ ⊤)
    (f : D → ℤ) :
    ∑ x, f x = f ⊥ + (f ⊤ + ∑ x ∈ A, f x) := by
  have h : (univ : Finset D) = insert ⊥ (insert ⊤ A) := by
    ext x
    simp only [mem_univ, mem_insert, hA]
    tauto
  rw [h, sum_insert (by simp [hA]), sum_insert (by simp [hA])]

theorem values (hA : ∀ x, x ∈ A ↔ x ≠ ⊥ ∧ x ≠ ⊤)
    (hthree : A.card = 3) (hcov : ∀ x ∈ A, Icc ⊥ x = {⊥, x}) :
    (∀ x ∈ A, mu ℤ (⊥ : D) x = -1) ∧ mu ℤ (⊥ : D) ⊤ = 2 := by
  have ha : ∀ x ∈ A, mu ℤ (⊥ : D) x = -1 := by
    intro x hx
    have hne := ((hA x).mp hx).1.symm
    have h := sum_Icc_mu_right (𝕜 := ℤ) (⊥ : D) x
    rw [hcov x hx, sum_insert (by simp [hne]), sum_singleton, mu_self, if_neg hne] at h
    omega
  refine ⟨ha, ?_⟩
  have h := sum_Icc_mu_right (𝕜 := ℤ) (⊥ : D) ⊤
  have hall : Icc (⊥ : D) ⊤ = univ := by ext; simp
  rw [hall, split_sum hA, mu_self, if_neg bot_ne_top, sum_congr rfl ha,
    sum_const, hthree] at h
  norm_num at h
  omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def shifted (m k d : ℕ) : ℤ := if d ≤ k then row m (k-d) else 0

theorem shifted_sum (k d : ℕ) :
    (∑ s : Finset ι, if d + s.card = k then mu ℤ ∅ s else 0) =
      shifted (Fintype.card ι) k d := by
  unfold shifted
  split
  · have he : (univ.filter fun s : Finset ι => d + s.card = k) =
        (univ : Finset ι).powersetCard (k-d) := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      omega
    rw [← sum_filter, he]
    calc
      _ = ∑ _s ∈ (univ : Finset ι).powersetCard (k-d), (-1 : ℤ)^(k-d) := by
        refine sum_congr rfl fun s hs => ?_
        rw [boolean_mu, (mem_powersetCard.mp hs).2]
      _ = _ := by simp [row, card_powersetCard, mul_comm]
  · refine sum_eq_zero fun s _ => if_neg ?_
    omega

def grade (s : D × Finset ι) := codim s.1 + s.2.card

variable [DecidableLE D]

theorem product_row (hA : ∀ x, x ∈ A ↔ x ≠ ⊥ ∧ x ≠ ⊤)
    (hthree : A.card = 3) (hcov : ∀ x ∈ A, Icc ⊥ x = {⊥, x}) (k : ℕ) :
    (∑ s ∈ univ.filter (fun s : D × Finset ι => grade s = k), mu ℤ ⊥ s) =
      triangleRow (Fintype.card ι) k := by
  obtain ⟨ha, ht⟩ := values hA hthree hcov
  let m := Fintype.card ι
  rw [sum_filter, Fintype.sum_prod_type]
  calc
    _ = ∑ x : D, mu ℤ ⊥ x * shifted m k (codim x) := by
      refine sum_congr rfl fun x _ => ?_
      unfold m
      rw [← shifted_sum (ι := ι), mul_sum]
      refine sum_congr rfl fun s _ => ?_
      change (if codim x + s.card = k then
        mu ℤ ((⊥ : D), (∅ : Finset ι)) (x,s) else 0) = _
      rw [← mu_prod_mu, IncidenceAlgebra.prod_mk, mul_ite, mul_zero]
    _ = _ := by
      rw [split_sum hA, mu_self, ht]
      have hs : (∑ x ∈ A, mu ℤ ⊥ x * shifted m k (codim x)) =
          ∑ _x ∈ A, -shifted m k 1 := by
        refine sum_congr rfl fun x hx => ?_
        obtain ⟨hne, hne'⟩ := (hA x).mp hx
        simp [codim, hne, hne', ha x hx]
      rw [hs, sum_const, hthree]
      change _ = triangleRow m k
      match k with
      | 0 => simp [triangleRow, codim, shifted]
      | 1 => simp [triangleRow, codim, shifted]; ring
      | k+2 => simp [triangleRow, codim, shifted]; ring

theorem product_weight (hA : ∀ x, x ∈ A ↔ x ≠ ⊥ ∧ x ≠ ⊤)
    (hthree : A.card = 3) (hcov : ∀ x ∈ A, Icc ⊥ x = {⊥, x})
    {j : ℕ} (hj : 1 ≤ j) (hn : j ≤ Fintype.card ι + 2) :
    weight (fun s : D × Finset ι => Fintype.card ι + 2 - grade s) j ⊥ =
      exceptional (Fintype.card ι + 2) j := by
  let S := univ.filter (fun s : D × Finset ι => j ≤ Fintype.card ι + 2 - grade s)
  have h : ∀ s ∈ S, grade s ∈ range (Fintype.card ι + 2 - j + 1) := by
    intro s hs
    have := (mem_filter.mp hs).2
    exact mem_range.mpr (by omega)
  change ∑ s ∈ S, mu ℤ ⊥ s = _
  unfold exceptional
  rw [← sum_fiberwise_of_maps_to h, Nat.add_sub_cancel]
  refine sum_congr rfl fun k hk => ?_
  have he : (S.filter fun s => grade s = k) =
      univ.filter (fun s : D × Finset ι => grade s = k) := by
    rw [mem_range] at hk
    ext s
    simp only [S, mem_filter, mem_univ, true_and]
    omega
  rw [he]
  exact product_row hA hthree hcov k

end GrossCrossings.Directional.WindowTriangle
