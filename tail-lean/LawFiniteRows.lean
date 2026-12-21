import LawAxisRows

/-!
# A finite interface for short-axis scores

Only compatible unit classes modulo 24 and modulo d need to be checked.
The tests in FiniteRows use integer arithmetic. The score is the
first differing layer m of a winning pair, giving slope 4m/d, or 0
if there is no winning direction. A score equal to d/24 contributes
no obstruction. This file does not assume a formula for computing m.
-/

namespace LowerLaw

/-- Compare a score to every matching table threshold, with all indices bounded. -/
def FiniteRows (score : ℤ → ℤ → ℕ) : Prop :=
  ∀ d ∈ List.range 300, 3 ≤ d → ∀ a ∈ Table.units, ∀ r ∈ List.range d,
    Nat.Coprime r d → a % Nat.gcd 24 d = r % Nat.gcd 24 d →
    ((d < 24 * score d r ↔ Table.axisRows a d r ≠ []) ∧
      ∀ s ∈ Table.axisRows a d r, s.num * (24 * score d r - d) = s.den * d)

instance (score : ℤ → ℤ → ℕ) : Decidable (FiniteRows score) := by
  unfold FiniteRows
  infer_instance

private theorem prime_unit {p : ℕ} (hp : 300 < p) (hprime : p.Prime) :
    p % 24 ∈ Table.units := by
  have h2 : p % 2 ≠ 0 := by
    intro h
    have h' := (Nat.dvd_prime hprime).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have h' := (Nat.dvd_prime hprime).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  simp only [Table.units, List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem threshold_iff {m d : ℕ} {x : ℝ} {s : Table.Row}
    (hden : 0 < s.den) (h : d < 24 * m) (he : s.num * (24 * m - d) = s.den * d) :
    (s.num : ℝ) < s.den*x ↔ (d : ℝ) < (24 * (m : ℝ) - d)*x := by
  have hs : 0 < 24 * (m : ℝ) - d := sub_pos.mpr (by exact_mod_cast h)
  have hb : 0 < (s.den : ℝ) := by exact_mod_cast hden
  have he' := congrArg (fun v : ℕ => (v : ℝ)) he
  simp only [Nat.cast_mul, Nat.cast_sub h.le, Nat.cast_ofNat] at he'
  calc
    _ ↔ (s.num : ℝ) * (24 * (m : ℝ) - d) < s.den*x * (24 * (m : ℝ) - d) :=
      (mul_lt_mul_iff_left₀ hs).symm
    _ ↔ (s.den : ℝ) * d < s.den * ((24 * (m : ℝ) - d)*x) := by
      rw [he', mul_assoc, mul_comm x]
    _ ↔ _ := mul_lt_mul_iff_right₀ hb

theorem tableHit_iff_score (score : ℤ → ℤ → ℕ) (hf : FiniteRows score)
    (score_mod : ∀ d r : ℤ, score d (r%d) = score d r)
    (p : ℕ) (hp : 300 < p) (hprime : p.Prime) (x : ℝ) (hx : 20 < x) :
    tableHit (p:ℤ) x ↔ ∃ d : ℤ, 3 ≤ d ∧ d < 300 ∧
      (d:ℝ) < (24 * (score d (p:ℤ):ℝ) - d)*x := by
  have hu := prime_unit hp hprime
  have single (d : ℕ) (hl : 3 ≤ d) (hh : d < 300) :
      (∃ s ∈ Table.axisRows ((p:ℤ) % 24).toNat d ((p:ℤ) % d).toNat,
        (s.num : ℝ) < s.den*x) ↔ (d:ℝ) < (24 * (score d p : ℝ) - d)*x := by
    have hc : Nat.Coprime (p%d) d := by
      have hcp : Nat.Coprime p d := hprime.coprime_iff_not_dvd.mpr
        (fun h => by have := Nat.le_of_dvd (by omega : 0 < d) h; omega)
      change Nat.gcd (p%d) d = 1
      rw [← Nat.gcd_rec]
      exact hcp.symm
    have hcrt : p%24 % Nat.gcd 24 d = p%d % Nat.gcd 24 d := by
      rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left 24 d),
        Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right 24 d)]
    have hh' := hf d (List.mem_range.mpr hh) hl (p%24) hu (p%d)
      (List.mem_range.mpr (Nat.mod_lt _ (by omega))) hc hcrt
    rw [Int.natCast_emod, score_mod] at hh'
    obtain ⟨hne,he⟩ := hh'
    change (∃ s ∈ Table.axisRows (p%24) d (p%d), (s.num : ℝ) < s.den*x) ↔ _
    have hiff (s : Table.Row) (hs : s ∈ Table.axisRows (p%24) d (p%d)) :
        (s.num : ℝ) < s.den*x ↔ (d:ℝ) < (24 * (score d p : ℝ) - d)*x := by
      have hg : s ∈ Table.units.flatMap Table.rows :=
        List.mem_flatMap.mpr ⟨p%24, hu, (List.mem_filter.mp hs).1⟩
      exact threshold_iff (Table.table_shape s hg).2.2.2
        (hne.mpr (List.ne_nil_of_mem hs)) (he s hs)
    constructor
    · rintro ⟨s,hs,hlt⟩
      exact (hiff s hs).mp hlt
    · intro hlt
      have hm : d < 24 * score d p := by
        have hpos := lt_of_le_of_lt (Nat.cast_nonneg (α := ℝ) d) hlt
        have hgap := pos_of_mul_pos_left hpos (by linarith : 0 ≤ x)
        exact_mod_cast sub_pos.mp hgap
      obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ (hne.mp hm)
      exact ⟨s,hs,(hiff s hs).mpr hlt⟩
  rw [tableHit_iff_axisRows]
  constructor
  · rintro ⟨d,hl,hh,h⟩
    exact ⟨d,by omega,by omega,by simpa using (single d hl hh).mp h⟩
  · rintro ⟨d,hl,hh,h⟩
    lift d to ℕ using (by omega)
    refine ⟨d, by omega, by omega, (single d (by omega) (by omega)).mpr ?_⟩
    simpa using h

end LowerLaw

#print axioms LowerLaw.tableHit_iff_score
