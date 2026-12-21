import LawFiniteRows

/-!
# Verification of short-axis rows on representatives of square classes

The lookup data at r give (t,a,m), where r is a unit-square multiple
of a representative t and m is its score. OrbitCover checks only small
integer operations. OrbitRows compares the sign table with those scores
once per representative. No uniqueness of the representatives is required.

The transfer proof uses the checked divisibility of every prime labelling
a sign by the axis d. Its two remaining score inputs are invariance under
unit squares and the actual scores at the listed representatives.
-/

namespace LowerLaw

def OrbitCover (d : ℕ) (lookup : ℕ → ℕ × ℕ × ℕ) (reps : List (ℕ × ℕ)) : Prop :=
  ∀ r ∈ List.range d, Nat.Coprime r d →
    Nat.Coprime (lookup r).2.1 d ∧
    r % d = (lookup r).2.1 * (lookup r).2.1 * (lookup r).1 % d ∧
    r % Nat.gcd 24 d = (lookup r).1 % Nat.gcd 24 d ∧
    ((lookup r).1, (lookup r).2.2) ∈ reps

def OrbitRows (d : ℕ) (reps : List (ℕ × ℕ)) : Prop :=
  ∀ z ∈ reps, ∀ a ∈ Table.units, a % Nat.gcd 24 d = z.1 % Nat.gcd 24 d →
    ((d < 24*z.2 ↔ Table.axisRows a d z.1 ≠ []) ∧
      ∀ s ∈ Table.axisRows a d z.1, s.num*(24*z.2 - d) = s.den*d)

instance (d : ℕ) (lookup : ℕ → ℕ × ℕ × ℕ) (reps : List (ℕ × ℕ)) :
    Decidable (OrbitCover d lookup reps) := by
  unfold OrbitCover
  infer_instance

instance (d : ℕ) (reps : List (ℕ × ℕ)) : Decidable (OrbitRows d reps) := by
  unfold OrbitRows
  infer_instance

private theorem positive_mul {r s a : ℤ} {q : ℕ}
    (h : s ≡ a^2*r [ZMOD (q : ℤ)]) (hp : positive r q) : positive s q := by
  obtain ⟨y, hy⟩ := hp
  have he : (a*y)^2 + 6*s ≡ a^2*(y^2 + 6*r) [ZMOD (q : ℤ)] := by
    rw [show a^2*(y^2 + 6*r) = (a*y)^2 + 6*(a^2*r) by ring]
    exact (Int.ModEq.refl _).add (h.mul_left 6)
  refine ⟨a*y, ?_⟩
  have hd : (q : ℤ) ∣ a^2*(y^2 + 6*r) := dvd_mul_of_dvd_right hy _
  rw [Int.dvd_iff_emod_eq_zero] at hd ⊢
  exact Eq.trans he hd

theorem positive_square_class {r s a d : ℤ} {q : ℕ}
    (ha : IsCoprime a d) (hs : s ≡ a^2*r [ZMOD d]) (hq : (q : ℤ) ∣ d) :
    positive r q ↔ positive s q := by
  refine ⟨positive_mul (hs.of_dvd hq), ?_⟩
  obtain ⟨b,c,hb⟩ := ha
  have hu : b*a ≡ 1 [ZMOD d] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨c, by linear_combination -hb⟩
  have h := (hu.pow 2).mul_right r
  rw [mul_pow, one_pow, one_mul, mul_assoc] at h
  exact positive_mul ((h.symm.trans (hs.symm.mul_left (b^2))).of_dvd hq)

private theorem squareTest_nat (r : ℕ) {q : ℕ} (hq : 0 < q) :
    Table.squareTest q r = true ↔ positive (r : ℤ) q := by
  have hd : r < q * (r+1) := by nlinarith
  have h := Table.squareTest_iff (r : ℤ) hq (by omega : 0 < q * (r+1))
    (dvd_mul_right q (r+1))
  rw [← Int.natCast_emod, Nat.mod_eq_of_lt hd] at h
  exact h

theorem mem_axisRows_square_class {a d r t u : ℕ} (ha : a ∈ Table.units)
    (hu : Nat.Coprime u d) (hc : (r : ℤ) ≡ (u:ℤ)^2 * t [ZMOD (d : ℤ)])
    (s : Table.Row) :
    s ∈ Table.axisRows a d r ↔ s ∈ Table.axisRows a d t := by
  simp only [Table.axisRows, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true]
  by_cases hs : s ∈ Table.rows a
  · by_cases hd : s.axis = d
    · have hmem : s ∈ Table.units.flatMap Table.rows :=
        List.mem_flatMap.mpr ⟨a, ha, hs⟩
      have he (q : ℕ) (hq : q ∈ s.pos ++ s.neg) :
          Table.squareTest q r = Table.squareTest q t := by
        obtain ⟨h5, _, hdv⟩ := Table.signs_divide s hmem q hq
        rw [hd] at hdv
        have hq0 : 0 < q := by omega
        have hqi : (q : ℤ) ∣ (d : ℤ) := by exact_mod_cast hdv
        have hsign := (squareTest_nat r hq0).trans
          ((positive_square_class hu.isCoprime hc hqi).symm.trans (squareTest_nat t hq0).symm)
        exact Bool.eq_iff_iff.mpr hsign
      simp only [hs, hd, true_and]
      refine and_congr (forall_congr' fun q => forall_congr' fun hq => ?_)
        (forall_congr' fun q => forall_congr' fun hq => ?_)
      · rw [he q (List.mem_append_left _ hq)]
      · rw [he q (List.mem_append_right _ hq)]
    · simp [hd]
  · simp [hs]

theorem finiteRows_of_orbits (score : ℤ → ℤ → ℕ)
    (lookup : ℕ → ℕ → ℕ × ℕ × ℕ) (reps : ℕ → List (ℕ × ℕ))
    (hsquare : ∀ {r s d a : ℤ}, 3 ≤ d → d < 300 → IsCoprime a d →
      s ≡ a^2*r [ZMOD d] → score d r = score d s)
    (hcover : ∀ d ∈ List.range 300, 3 ≤ d → OrbitCover d (lookup d) (reps d))
    (hrows : ∀ d ∈ List.range 300, 3 ≤ d → OrbitRows d (reps d))
    (hscore : ∀ d ∈ List.range 300, 3 ≤ d → ∀ z ∈ reps d, score d z.1 = z.2) :
    FiniteRows score := by
  intro d hd h3 a ha r hr hcop hcompat
  have hd' := List.mem_range.mp hd
  have h := hcover d hd h3 r hr hcop
  generalize lookup d r = triple at h
  obtain ⟨t,u,m⟩ := triple
  dsimp only at h
  obtain ⟨hu,hc,hg,hm⟩ := h
  have hi : (r : ℤ) ≡ (u:ℤ)^2 * t [ZMOD (d : ℤ)] := by
    change (r : ℤ) % d = ((u:ℤ)^2 * t) % d
    rw [sq]
    exact_mod_cast hc
  have hv := hsquare (by omega) (by omega) hu.isCoprime hi
  have hv' : score d t = m := hscore d hd h3 (t,m) hm
  rw [← hv, hv']
  have he := mem_axisRows_square_class ha hu hi
  obtain ⟨hne,heq⟩ := hrows d hd h3 (t,m) hm a ha (hcompat.trans hg)
  refine ⟨hne.trans ?_, fun s hs => heq s ((he s).mp hs)⟩
  constructor
  · intro hnt
    obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ hnt
    exact List.ne_nil_of_mem ((he s).mpr hs)
  · intro hnr
    obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ hnr
    exact List.ne_nil_of_mem ((he s).mp hs)

end LowerLaw

#print axioms LowerLaw.positive_square_class
#print axioms LowerLaw.mem_axisRows_square_class
#print axioms LowerLaw.finiteRows_of_orbits
