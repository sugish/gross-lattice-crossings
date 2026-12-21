import GrossCrossings.Directional.FrobeniusWitness

/-!
# The ordinary Frobenius number and the positive-coefficient gap

The ordinary gap is taken in the integers, including the value `-1`.
Repetitions among the generators do not affect the ordinary gap.
Every indexed occurrence contributes to the shift for the positive gap.
-/

open Finset GrossCrossings.Directional.FrobeniusWitness

namespace GrossCrossings.Directional.FrobeniusOrdinary

variable {ι : Type*} [Fintype ι]

/-- An integer represented by nonnegative multiples of the indexed generators and `q`. -/
def NonnegRep (a : ι → ℕ) (q : ℕ) (z : ℤ) : Prop :=
  ∃ x : ι → ℕ, ∃ t : ℕ, (((∑ i, a i * x i) + q * t : ℕ) : ℤ) = z

/-- The ordinary Frobenius number for primitive inputs with `q > 0`. -/
noncomputable def g (a : ι → ℕ) (q : ℕ) : ℤ :=
  sSup {z : ℤ | ¬ NonnegRep a q z}

/-- Subtract the mandatory copies in the integers, without truncation at zero. -/
theorem nonnegRep_shift (a : ι → ℕ) (q m : ℕ) :
    NonnegRep a q ((m : ℤ) - ↑((∑ i, a i) + q)) ↔ Rep a q m := by
  constructor
  · rintro ⟨x, t, he⟩
    refine ⟨fun i => x i + 1, t + 1, fun _ => Nat.succ_pos _, Nat.succ_pos _, ?_⟩
    simp only [mul_add, mul_one, sum_add_distrib]
    omega
  · rintro ⟨x, t, hx, ht, he⟩
    refine ⟨fun i => x i - 1, t - 1, ?_⟩
    have hi (i : ι) : a i * (x i - 1) + a i = a i * x i := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ x i from hx i)]
    have hs : (∑ i, a i * (x i - 1)) + (∑ i, a i) = ∑ i, a i * x i := by
      rw [← sum_add_distrib]
      simp_rw [hi]
    have hq : q * (t - 1) + q = q * t := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ t from ht)]
    dsimp only
    omega

theorem nonnegRep_iff_mem (a : ι → ℕ) (q m : ℕ) :
    NonnegRep a q m ↔ m ∈ AddSubmonoid.closure (insert q (Set.range a)) := by
  rw [← rep_shift, ← nonnegRep_shift]
  simp

variable {a : ι → ℕ} {q : ℕ}

private theorem shifted_isGreatest (hp : Primitive a q) (hq : 0 < q) :
    IsGreatest {z : ℤ | ¬ NonnegRep a q z} ((f a q : ℤ) - ↑((∑ i, a i) + q)) := by
  refine ⟨fun h => last_gap hp hq ((nonnegRep_shift ..).mp h), ?_⟩
  intro z hz
  by_contra! hlt
  let m := (z + ↑((∑ i, a i) + q)).toNat
  have he : z = (m : ℤ) - ↑((∑ i, a i) + q) := by unfold m; omega
  apply hz
  rw [he, nonnegRep_shift]
  exact rep_of_lt hp (by omega)

/-- The integer supremum defining `g` is attained. -/
theorem g_isGreatest (hp : Primitive a q) (hq : 0 < q) :
    IsGreatest {z : ℤ | ¬ NonnegRep a q z} (g a q) := by
  rw [g, (shifted_isGreatest hp hq).csSup_eq]
  exact shifted_isGreatest hp hq

/-- The positive-coefficient gap is the ordinary gap plus all generators. -/
theorem f_eq_g_add_sum (hp : Primitive a q) (hq : 0 < q) :
    (f a q : ℤ) = g a q + ↑((∑ i, a i) + q) := by
  rw [g, (shifted_isGreatest hp hq).csSup_eq, sub_add_cancel]

/-- The ordinary gap is `-1` precisely when one of the generators is `1`. -/
theorem g_eq_neg_one_iff (hp : Primitive a q) (hq : 0 < q) :
    g a q = -1 ↔ 1 ∈ insert q (Set.range a) := by
  obtain ⟨h₁, h₂⟩ := g_isGreatest hp hq
  constructor
  · intro he
    apply Nat.one_mem_closure_iff.mp
    apply (nonnegRep_iff_mem a q 1).mp
    by_contra hn
    have := h₂ (a := ((1 : ℕ) : ℤ)) hn
    omega
  · intro h
    have lb : (-1 : ℤ) ≤ g a q := h₂ (by rintro ⟨x, t, he⟩; omega)
    suffices g a q < 0 by omega
    by_contra! hg
    apply h₁
    rw [← Int.toNat_of_nonneg hg, nonnegRep_iff_mem]
    exact AddSubmonoid.closure_mono (Set.singleton_subset_iff.mpr h)
      (Nat.addSubmonoidClosure_one.ge ⟨⟩)

/-- On natural values `g` is exactly Mathlib's Frobenius number. -/
theorem g_eq_nat_iff (hp : Primitive a q) (hq : 0 < q) (m : ℕ) :
    g a q = m ↔ FrobeniusNumber m (insert q (Set.range a)) := by
  obtain ⟨h₁, h₂⟩ := g_isGreatest hp hq
  change ¬ NonnegRep a q (g a q) at h₁
  rw [frobeniusNumber_iff, ← nonnegRep_iff_mem]
  constructor
  · intro he
    rw [he] at h₁
    refine ⟨h₁, fun k hk => (nonnegRep_iff_mem a q k).mp ?_⟩
    by_contra hn
    have := h₂ (a := (k : ℤ)) hn
    omega
  · rintro ⟨hn, h⟩
    have := h₂ (a := (m : ℤ)) hn
    by_contra he
    apply h₁
    rw [← Int.toNat_of_nonneg (show 0 ≤ g a q by omega), nonnegRep_iff_mem]
    exact h _ (by omega)

end GrossCrossings.Directional.FrobeniusOrdinary
