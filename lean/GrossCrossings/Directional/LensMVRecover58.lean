import GrossCrossings.Directional.LensMVBase57

/-! # Recovering a polynomial representative of the incoming class

The first visible coordinate gives the coefficient directly. Outside its
window use the shifted second coordinate with the opposite sign.
-/

noncomputable section

namespace GrossCrossings.Directional.LensMV58

open Polynomial Finset LensMV57 LensPoly56

def Edge (Q k : ℕ) (U V : Pair) : Prop :=
  k = Q → U.1.coeff (Q-1) = V.1.coeff (Q-1) ∧ U.2.coeff 0 = V.2.coeff 0

def delta (p Q k : ℕ) (U V : Pair) (n : ℕ) : ℤ :=
  if n+1 < k then
    (if k-1 < n+Q then (U.1.coeff n - V.1.coeff n) / (p:ℤ)
     else -((U.2.coeff (n+1) - V.2.coeff (n+1)) / (p:ℤ)))
  else 0

def recovered (p Q k : ℕ) (U V : Pair) : Polynomial ℤ :=
  ∑ n ∈ range k, monomial n (delta p Q k U V n)

theorem recovered_coeff (p Q k : ℕ) (U V : Pair) (n : ℕ) :
    (recovered p Q k U V).coeff n = delta p Q k U V n := by
  rw [recovered,finsetSum_coeff,sum_eq_single n]
  · simp only [coeff_monomial,if_true]
  · intro i _ hi
    rw [coeff_monomial,if_neg (by omega)]
  · intro hn
    have hk : k ≤ n := not_lt.mp (mt mem_range.mpr hn)
    rw [delta,if_neg (by omega : ¬ n+1 < k)]
    simp

theorem recovered_source (p Q k : ℕ) (U V : Pair) : Source k (recovered p Q k U V) := by
  intro n hn
  rw [recovered_coeff,delta,if_neg (not_lt_of_ge hn)]

#print axioms recovered_coeff
#print axioms recovered_source

end GrossCrossings.Directional.LensMV58
