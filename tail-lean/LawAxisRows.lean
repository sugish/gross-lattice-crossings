import LawTable

/-!
# Finite per-axis evaluation of the 247 sign conditions

For a fixed axis d, the table can be evaluated using just the residue
modulo 24 and the residue modulo d. Each sign uses a bounded square test.
This does not assert completeness of the original lattice profile list.
-/

namespace LowerLaw
namespace Table

def squareTest (q r : ℕ) : Bool :=
  (List.range q).any fun y => (y*y + 6*r) % q == 0

private theorem residue {y : ℤ} {d : ℕ} (hd : 0 < d) :
    y ≡ ((y % d).toNat : ℤ) [ZMOD (d : ℤ)] := by
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity : (d : ℤ) ≠ 0))]
  exact (Int.emod_emod _ _).symm

private theorem test_congr {p y : ℤ} {q r z : ℕ}
    (hp : p ≡ r [ZMOD (q : ℤ)]) (hy : y ≡ z [ZMOD (q : ℤ)]) :
    (q : ℤ) ∣ y^2 + 6*p ↔ (z*z + 6*r) % q = 0 := by
  have he : y^2 + 6*p ≡ (z : ℤ)*z + 6*r [ZMOD (q : ℤ)] := by
    rw [sq]
    exact (hy.mul hy).add (hp.mul_left 6)
  have h : (q : ℤ) ∣ y^2 + 6*p ↔ (q : ℤ) ∣ (z : ℤ)*z + 6*r := by
    rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
    exact iff_of_eq (congrArg (fun v : ℤ => v = 0) he)
  rw [h, ← Nat.dvd_iff_mod_eq_zero]
  norm_cast

theorem squareTest_iff (p : ℤ) {q d : ℕ} (hq : 0 < q) (hd : 0 < d) (hdq : q ∣ d) :
    squareTest q (p % d).toNat = true ↔ positive p q := by
  have hp : p ≡ ((p % d).toNat : ℤ) [ZMOD (q : ℤ)] :=
    (residue hd).of_dvd (by exact_mod_cast hdq)
  simp only [squareTest, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨z, _, hz⟩
    exact ⟨z, (test_congr hp (Int.ModEq.refl (z : ℤ))).mpr hz⟩
  · rintro ⟨y, hy⟩
    have hn := Int.emod_lt_of_pos y (show 0 < (q:ℤ) by positivity)
    exact ⟨(y % q).toNat, by omega, (test_congr hp (residue hq)).mp hy⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem signs_divide : ∀ s ∈ units.flatMap rows, ∀ q ∈ s.pos ++ s.neg,
    5 ≤ q ∧ q.Prime ∧ q ∣ s.axis := by decide +kernel

private theorem row_global {a : ℕ} {s : Row} (ha : a < 24) (hs : s ∈ rows a) :
    s ∈ units.flatMap rows := by
  have check : ∀ i : Fin 24, rows i.val ≠ [] → i.val ∈ units := by decide +kernel
  exact List.mem_flatMap.mpr ⟨a, check ⟨a,ha⟩ (List.ne_nil_of_mem hs), hs⟩

def axisRows (a d r : ℕ) : List Row :=
  (rows a).filter fun s => s.axis == d &&
    s.pos.all (fun q => squareTest q r) && s.neg.all (fun q => !squareTest q r)

theorem mem_axisRows {a d : ℕ} {s : Row} (ha : a < 24) (p : ℤ) :
    s ∈ axisRows a d (p % d).toNat ↔ s ∈ rows a ∧ s.axis = d ∧
      (∀ q ∈ s.pos, positive p q) ∧ (∀ q ∈ s.neg, ¬ positive p q) := by
  simp only [axisRows, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true]
  by_cases hs : s ∈ rows a
  · by_cases hd : s.axis = d
    · subst d
      have hall := row_global ha hs
      have hpos : 0 < s.axis := by have := (table_shape s hall).1; omega
      have he (q : ℕ) (hq : q ∈ s.pos ++ s.neg) :
          squareTest q (p % s.axis).toNat = true ↔ positive p q :=
        squareTest_iff p (by have := (signs_divide s hall q hq).1; omega)
          hpos (signs_divide s hall q hq).2.2
      simp only [hs, true_and]
      constructor
      · rintro ⟨hp,hn⟩
        exact ⟨fun q hq => (he q (List.mem_append_left _ hq)).mp (hp q hq),
          fun q hq h => by
            have h1 := (he q (List.mem_append_right _ hq)).mpr h
            have h0 := hn q hq
            simp [h1] at h0⟩
      · rintro ⟨hp,hn⟩
        exact ⟨fun q hq => (he q (List.mem_append_left _ hq)).mpr (hp q hq),
          fun q hq => by
            have h0 := mt (he q (List.mem_append_right _ hq)).mp (hn q hq)
            simpa using h0⟩
    · simp [hd]
  · simp [hs]

end Table

theorem tableHit_iff_axisRows (p : ℤ) (x : ℝ) :
    tableHit p x ↔ ∃ d : ℕ, 3 ≤ d ∧ d < 300 ∧
      ∃ s ∈ Table.axisRows (p % 24).toNat d (p % d).toNat, (s.num : ℝ) < s.den*x := by
  have ha : (p % 24).toNat < 24 := by omega
  constructor
  · rintro ⟨s, hs, hp, hn, ht⟩
    have h := Table.table_shape s (Table.row_global ha hs)
    exact ⟨s.axis, h.1, h.2.1, s, (Table.mem_axisRows ha p).mpr ⟨hs,rfl,hp,hn⟩, ht⟩
  · rintro ⟨d, _, _, s, hs, ht⟩
    obtain ⟨hr, _, hp, hn⟩ := (Table.mem_axisRows ha p).mp hs
    exact ⟨s,hr,hp,hn,ht⟩

end LowerLaw

#print axioms LowerLaw.Table.squareTest_iff
#print axioms LowerLaw.Table.signs_divide
#print axioms LowerLaw.Table.mem_axisRows
#print axioms LowerLaw.tableHit_iff_axisRows
