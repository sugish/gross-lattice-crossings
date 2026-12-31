import GrossCrossings.Directional.LensFold37

/-! Dimension bookkeeping for a product along a cellular diagonal.
A permitted bound gives simultaneous lower bounds in the left projection,
the right projection and the whole product. Only lists of the specified
length will be tested. -/

namespace GrossCrossings.Directional.LensCost37

open List (replicate)

variable {A B : Type*} {p n w d : ℕ}
  {cost : A → ℕ → ℕ → ℕ → Prop}

/-- A choice of one representative per entry with the indicated total costs. -/
inductive Bill (cost : A → ℕ → ℕ → ℕ → Prop) : List A → ℕ → ℕ → ℕ → Prop
  | nil : Bill cost [] 0 0 0
  | cons {x xs a b c i j k} : cost x a b c → Bill cost xs i j k →
      Bill cost (x :: xs) (a+i) (b+j) (c+k)

theorem Bill.prefix {xs : List A} {x : A} {a b c i j k : ℕ}
    (h : Bill cost xs i j k) (hx : cost x a b c) (l : ℕ) :
    Bill cost (replicate l x ++ xs) (l*a+i) (l*b+j) (l*c+k) := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    rw [List.replicate_succ, List.cons_append, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul,
      Nat.add_comm (l*a) a, Nat.add_comm (l*b) b, Nat.add_comm (l*c) c,
      Nat.add_assoc, Nat.add_assoc b, Nat.add_assoc c]
    exact .cons hx ih

theorem grouped {X Y E : A} (hX : cost X n 0 n) (hY : cost Y 0 n n)
    (hE : cost E 0 0 (n+1)) (k l j : ℕ) :
    Bill cost (replicate k X ++ replicate l Y ++ replicate j E)
      (k*n) (l*n) ((k+l+j)*n+j) := by
  have h := (((Bill.nil (cost := cost)).prefix hE j).prefix hY l).prefix hX k
  rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc (k*n+l*n)]
  simpa only [List.append_nil, List.append_assoc, Nat.mul_zero, Nat.zero_add,
    Nat.add_zero, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using h

/-- A nonzero product requires a point with a non-infinite value. The
three bounds are the available dimensions on that point's cells. -/
def Fits [AddCommMonoid B] (cost : A → ℕ → ℕ → ℕ → Prop) (Ψ : List A → B) (Q n w : ℕ) : Prop :=
  ∀ (xs : List A) (i j k : ℕ), xs.length = 2*Q-1 → Bill cost xs i j k → Ψ xs ≠ 0 →
    i < Q*n ∧ j < Q*n ∧ k ≤ (2*Q-1)*n + w

theorem vanish [AddCommGroup A] [AddCommMonoid B] (Ψ : List A → B)
    (sym : ∀ l l' : List A, List.Perm l l' → Ψ l = Ψ l')
    (add : ∀ x y xs, Ψ ((x + y) :: xs) = Ψ (x :: xs) + Ψ (y :: xs))
    (hp : p.Prime) (hw : w ≤ d) (X Y E : A)
    (hX : cost X n 0 n) (hY : cost Y 0 n n) (hE : cost E 0 0 (n+1))
    (hstep : ∀ s : ℕ, cost ((p^s : ℕ) • X) (n + min s (w+1)) 0 (n + min s (w+1)))
    (fit : Fits cost Ψ (p^d) n w) :
    Ψ (replicate (2*p^d - 1) (X + Y + E)) = 0 := by
  apply LensFold37.fold_zero Ψ sym add hp hw X Y E
  · intro k l j h hbad
    by_contra hne
    have ⟨hl, hr, ht⟩ := fit _ _ _ _ (by
      simp only [List.length_append, List.length_replicate, h]) (grouped hX hY hE k l j) hne
    rw [h] at ht
    rcases hbad with hk|hl'|hj
    · exact hl.not_ge (Nat.mul_le_mul_right n hk)
    · exact hr.not_ge (Nat.mul_le_mul_right n hl')
    · omega
  · intro k l j s h hk hbad
    by_contra hne
    have hb := Bill.cons (hstep s) (grouped hX hY hE (k-1) l j)
    have ht := (fit _ _ _ _ (by
      simp only [List.length_cons, List.length_append, List.length_replicate]
      omega) hb hne).2.2
    rw [← h, show k + l + j = (k-1+l+j)+1 by omega, Nat.succ_mul] at ht
    omega

#print axioms vanish

end GrossCrossings.Directional.LensCost37
