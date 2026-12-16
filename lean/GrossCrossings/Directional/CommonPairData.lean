import GrossCrossings.Directional.AxisThirtyOne
import GrossCrossings.Directional.AxisThirtyOneRoot
import GrossCrossings.Directional.PlaneFormClass
import GrossCrossings.Directional.PlaneLift31Small
import GrossCrossings.Directional.IsometricCounts

/-!
# Coordinate planes for the two lower-bound constructions

Retain the pair itself, with its common first squared length and both
binary Gram determinants. This permits a common rational presentation
without classifying all rational quaternion algebras.
-/

open Matrix
namespace GrossCrossings.Directional.GrossBridge

/-- For every sufficiently large prime one of two explicit pairs gives
a delay up to p/6. The marked coordinate planes have equal determinant
except in the norm-31 construction, where their ratio is two. -/
theorem common_pair_data {p : ℕ} (hp : p.Prime) (hs : 1468408 ≤ p) :
    ∃ M N : Mat, Admissible p M ∧ Admissible p N ∧
    (¬ ∃ Q : Mat, N.adjugate = Qᵀ * M.adjugate * Q) ∧
    (∀ n : ℤ, 0 < n → 6*n < (p:ℤ) → count M n ≤ count N n) ∧
    ∃ (i j : Fin 3) (a b b' : ℕ), 0 < a ∧ 0 < b ∧ 0 < b' ∧
      M.adjugate i i = (a:ℤ) ∧
      M.adjugate i i * M.adjugate j j - M.adjugate i j ^ 2 = (b:ℤ) ∧
      N.adjugate i i = (a:ℤ) ∧
      N.adjugate i i * N.adjugate j j - N.adjugate i j ^ 2 = (b':ℤ) ∧
      (b = b' ∨ (a = 31 ∧ b = 8*p ∧ b' = 4*p)) := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  by_cases h31 : legendreSym 31 (-6 * (p : ℤ)) = 1
  · obtain ⟨t, ht⟩ := reduced23_exists hp (by omega)
    obtain ⟨a,b,c,hr,hac,ha,hd,rep⟩ := planeSupply_of_reduced31_small hs h31 ht
    obtain ⟨N,S,r,hdet,hred⟩ := Glue.rebase hr hac ha hd rep
    have h' : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
    have hn := (Glue.reduced_inputs h' hdet hred).2.1
    obtain ⟨h₁,h₅,hniso,he⟩ := Glue.reduced_pair h' hdet hred
    obtain ⟨_,_,e₁,e₅⟩ := Glue.completions hdet
    simp only [markedGram, Prod.mk.injEq] at e₁ e₅
    have a₁ : Admissible p (Glue.one N S r) :=
      ⟨h₁, ⟨6,S,0,N,r,1,rfl⟩,Or.inr ⟨by change (0:ℤ) < 12; decide,
        by rw [e₁.2.1]; exact hn⟩⟩
    have a₅ : Admissible p (Glue.five N S r) :=
      ⟨h₅, ⟨6,S+r^2,2*r,N+1,5*r,5,rfl⟩,Or.inr ⟨by change (0:ℤ) < 12; decide,
        by rw [e₅.2.1]; exact hn⟩⟩
    refine ⟨_,_,a₁,a₅,hniso,?_,0,1,(Glue.n N).toNat,24*p,24*p,
      by omega, by omega, by omega, ?_, ?_, ?_, ?_, Or.inl rfl⟩
    · intro m _ hm
      apply le_of_eq
      unfold count
      congr 1
      ext v
      exact and_congr_right (fun _ => he m hm _ _ _)
    · exact e₁.2.1.trans (Int.toNat_of_nonneg hn.le).symm
    · rw [e₁.2.1, e₁.1, e₁.2.2, hdet]
      push_cast
      rfl
    · exact e₅.2.1.trans (Int.toNat_of_nonneg hn.le).symm
    · rw [e₅.2.1, e₅.1, e₅.2.2, hdet]
      push_cast
      rfl
  obtain ⟨c,t,h₁,h₂,hc⟩ := thirty_one_root hp (by omega) h31
  have h : ThirtyOne.Data p c t := ⟨hp,by omega,⟨h₁,h₂⟩,hc⟩
  refine ⟨_,_,h.models.1,h.models.2,?_,?_,2,1,31,8*p,4*p,by decide,
    by omega, by omega, ?_, ?_, ?_, ?_, Or.inr ⟨rfl,rfl,rfl⟩⟩
  · rintro ⟨Q,hQ⟩
    have hu := Int.isUnit_iff.mpr (adjugate_isometry_det hp.pos
      h.models.1.1 h.models.2.1 hQ)
    exact (ne_of_lt h.first.1.2) (congrFun (count_eq_of_isometry hu hQ).symm _)
  · intro n hn hsmall
    by_contra! hlt
    have hle := h.first.2 (show 0 < n ∧ _ from ⟨hn,hlt⟩)
    linarith only [hsmall, hle, h.bounds.1, sq_nonneg t, hn]
  all_goals
    simp only [ThirtyOne.left, ThirtyOne.right, polar, Matrix.adjugate_fin_three,
      Matrix.cons_val, Matrix.of_apply, Nat.cast_mul, Nat.cast_ofNat, hc]
    ring

end GrossCrossings.Directional.GrossBridge
