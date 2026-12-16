import GrossCrossings.PadicDivision

/-! The binary norm of an inert quadratic extension, paired with a
second copy having coefficient of odd valuation. The primitive-vector
argument follows GrossCrossings.PadicDivision with variable coefficients. -/

namespace GrossCrossings.Directional.GrossBridge

variable {p : ℕ} [Fact p.Prime] {k d : ℤ}

private theorem inert_pair_zero (hd : legendreSym p (-d) = -1) {a b : ZMod p}
    (h : a^2 + (d : ZMod p)*b^2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · simp_all
  · exfalso
    apply (legendreSym.eq_neg_one_iff p).mp hd
    refine ⟨a/b, ?_⟩
    rw [Int.cast_neg]
    field_simp
    linear_combination -h

private theorem inert_dvd {a : ℤ_[p]} (h : PadicInt.toZMod a = 0) : (p : ℤ_[p]) ∣ a := by
  rwa [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
    RingHom.mem_ker]

/-- Reduce first at valuation zero, then divide by the uniformizer and
reduce again. Every integral solution is divisible by the uniformizer. -/
private theorem inert_four_zero (hk : (k : ZMod p) ≠ 0) (hd : legendreSym p (-d) = -1)
    (x : Fin 4 → ℤ_[p]) (he : (k : ℤ_[p])*((x 0)^2 + (d : ℤ_[p])*(x 1)^2) +
      (p : ℤ_[p])*((x 2)^2 + (d : ℤ_[p])*(x 3)^2) = 0) :
    ∀ i, PadicInt.toZMod (x i) = 0 := by
  have hmod := congrArg (PadicInt.toZMod (p := p)) he
  simp [hk] at hmod
  obtain ⟨h0,h1⟩ := inert_pair_zero hd hmod
  obtain ⟨a,ha⟩ := inert_dvd h0
  obtain ⟨b,hb⟩ := inert_dvd h1
  have hdiv : (p : ℤ_[p]) * k * (a^2 + (d : ℤ_[p])*b^2) +
      ((x 2)^2 + (d : ℤ_[p])*(x 3)^2) = 0 := by
    rw [ha,hb] at he
    apply mul_left_cancel₀ (show (p : ℤ_[p]) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    linear_combination he
  have hmod' := congrArg (PadicInt.toZMod (p := p)) hdiv
  simp at hmod'
  obtain ⟨h2,h3⟩ := inert_pair_zero hd hmod'
  intro i
  fin_cases i <;> assumption

/-- Scaling by a coordinate of maximal norm would produce a primitive
integral solution, impossible by the two reductions. -/
theorem padic_binary_obstruction_of_unit (hk : (k : ZMod p) ≠ 0)
    (hd : legendreSym p (-d) = -1) (x : Fin 4 → ℚ_[p])
    (he : (k : ℚ_[p])*((x 0)^2 + (d : ℚ_[p])*(x 1)^2) +
      (p : ℚ_[p])*((x 2)^2 + (d : ℚ_[p])*(x 3)^2) = 0) :
    ∀ i, x i = 0 := by
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (fun i => ‖x i‖) Finset.univ_nonempty
  by_cases hz : x m = 0
  · intro i
    have hi := hm i (Finset.mem_univ i)
    simpa [hz] using hi
  · exfalso
    let v : Fin 4 → ℤ_[p] := fun i => ⟨x i / x m, by
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr hz)).mpr (hm i (Finset.mem_univ i))⟩
    have hvec : (k : ℤ_[p])*((v 0)^2 + (d : ℤ_[p])*(v 1)^2) +
        (p : ℤ_[p])*((v 2)^2 + (d : ℤ_[p])*(v 3)^2) = 0 := by
      apply Subtype.ext
      change (k : ℚ_[p])*((x 0 / x m)^2 + (d : ℚ_[p])*(x 1 / x m)^2) +
        (p : ℚ_[p])*((x 2 / x m)^2 + (d : ℚ_[p])*(x 3 / x m)^2) = 0
      field_simp
      linear_combination he
    have hm' : v m = 1 := by
      apply Subtype.ext
      exact div_self hz
    have hbad := inert_four_zero hk hd v hvec m
    simp [hm'] at hbad

theorem padic_binary_obstruction (hk : 0 < k) (hkp : k < (p : ℤ))
    (hd : legendreSym p (-d) = -1) {A B C D : ℚ_[p]}
    (he : (k : ℚ_[p])*(A^2 + (d : ℚ_[p])*B^2) +
      (p : ℚ_[p])*(C^2 + (d : ℚ_[p])*D^2) = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have hu : (k : ZMod p) ≠ 0 := by
    intro h
    exact (not_le.mpr hkp) (Int.le_of_dvd hk ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp h))
  have h := padic_binary_obstruction_of_unit hu hd ![A,B,C,D] he
  exact ⟨h 0,h 1,h 2,h 3⟩

end GrossCrossings.Directional.GrossBridge
