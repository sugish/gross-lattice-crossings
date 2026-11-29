import GrossCrossings.Amplification
import GrossCrossings.GrossModel

/-! Lemma 5.2 for actual reduced-norm shells in two Hamilton orders. -/

namespace GrossCrossings.Lemma52

open GrossModel Lines

noncomputable section

/-- Points of the Gross lattice are quaternion elements, not lifts in the
order.  Thus the scalar kernel of the Gross projection is counted only once. -/
abbrev GrossPoints (B : Matrix Four Four ℝ) :=
  {z : H // ∃ a : H, InSpan B a ∧ gross a = z}

/-- Coordinate presentation of an embedded quaternion order of discriminant
p².  The coordinate equivalence and pairing describe the same integral
Gross lattice; no shell finiteness or Gram-minor divisibility is assumed. -/
structure Presentation (p : ℕ) where
  B : Matrix Four Four ℝ
  unit_mem : InSpan B 1
  mul_mem : ∀ a b, InSpan B a → InSpan B b → InSpan B (a*b)
  discr : (traceGram B).det = (p : ℝ)^2
  form : LinearMap.BilinForm ℤ Vec
  point : Vec ≃ GrossPoints B
  point_zero : (point 0).val = 0
  pair : ∀ x y, (form x y : ℝ) = ((point x).val * star (point y).val).re

theorem Presentation.norm_cast {p : ℕ} (O : Presentation p) (x : Vec) :
    (O.form x x : ℝ) = Quaternion.normSq (O.point x).val := O.pair x x

theorem Presentation.positive {p : ℕ} (O : Presentation p) (x : Vec) (hx : x ≠ 0) :
    0 < O.form x x := by
  have hn : (O.point x).val ≠ 0 := by
    intro h
    exact hx (O.point.injective (Subtype.ext (h.trans O.point_zero.symm)))
  have hpos := lt_of_le_of_ne (Quaternion.normSq_nonneg (a := (O.point x).val))
    (Quaternion.normSq_ne_zero.mpr hn).symm
  rw [← O.norm_cast] at hpos
  exact_mod_cast hpos

theorem Presentation.symmetric {p : ℕ} (O : Presentation p) (x y : Vec) :
    O.form x y = O.form y x := by
  apply Int.cast_injective (α := ℝ)
  rw [O.pair, O.pair]
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

def Presentation.datum {p : ℕ} (O : Presentation p) (v : Vec) : Datum :=
  Datum.ofPositive O.form O.symmetric O.positive v

/-- Ordinary representations as the cardinality of an actual quaternion norm shell. -/
def reps (B : Matrix Four Four ℝ) (n : ℕ) : ℕ :=
  Nat.card {z : GrossPoints B // Quaternion.normSq z.val = (n : ℝ)}

theorem Presentation.count_eq {p : ℕ} (O : Presentation p) (v : Vec) (n : ℕ) :
    shellCount (O.datum v) (n : ℤ) = reps O.B n := by
  apply Nat.card_congr
  refine O.point.subtypeEquiv ?_
  intro x
  change O.form x x = (n : ℤ) ↔ Quaternion.normSq (O.point x).val = (n : ℝ)
  rw [← O.norm_cast]
  exact_mod_cast Iff.rfl

theorem Presentation.gramQuotients {p d : ℕ} (O : Presentation p)
    (hp : 0 < p) (v : Vec) (hd : O.form v v = (d : ℤ)) :
    Amplification.GramQuotients (O.datum v) p d := by
  apply Amplification.gramQuotients_of_dvd _ hp
  · intro w
    change (O.form v w)^2 ≤ (d : ℤ) * O.form w w
    rw [← hd]
    exact gram_cauchy O.form O.symmetric O.positive v w
  · intro w
    change (4 * (p : ℤ)) ∣ (d : ℤ) * O.form w w - (O.form v w)^2
    obtain ⟨a, ha, hva⟩ := (O.point v).property
    obtain ⟨b, hb, hwb⟩ := (O.point w).property
    obtain ⟨k, hk⟩ := area_multiple p O.B O.discr O.unit_mem O.mul_mem ha hb
    rw [hva, hwb, areaSq, ← O.norm_cast, ← O.norm_cast, ← O.pair, hd] at hk
    refine ⟨k, ?_⟩
    exact_mod_cast hk

/-- One norm in the short range has a single absolute axial coordinate
across the two different orders, even if their Gram matrices differ. -/
theorem common_abs_on_shell {p d n : ℕ} (O O' : Presentation p)
    (hp : p.Prime) (h100 : 100 < p) (hd : 0 < d) (hsmall : d^4 ≤ p)
    (v v' x y : Vec) (hv : O.form v v = (d : ℤ)) (hv' : O'.form v' v' = (d : ℤ))
    (hn : n ≤ 7*p) (hx : O.form x x = (n : ℤ)) (hy : O'.form y y = (n : ℤ)) :
    |O.form v x| = |O'.form v' y| := by
  obtain ⟨q,hq⟩ := O.gramQuotients hp.pos v hv x
  obtain ⟨r,hr⟩ := O'.gramQuotients hp.pos v' hv' y
  change (d : ℤ) * O.form x x = 4*p*q+(O.form v x)^2 at hq
  change (d : ℤ) * O'.form y y = 4*p*r+(O'.form v' y)^2 at hr
  rw [hx] at hq
  rw [hy] at hr
  rcases Amplification.common_sign hp (Amplification.small_minimum h100 hd hsmall)
    (by exact_mod_cast hn) hq hr with h | h <;> simp [h]

/-- All strict discrepancies in the range of the amplification lemma, counted
by the norm shell in each quaternion algebra realization. -/
def strictIndices {p : ℕ} (O O' : Presentation p) : Finset ℕ :=
  (Finset.Icc 1 (7*p)).filter (fun n => reps O'.B n < reps O.B n)

/-- A common small represented norm is sufficient; in particular the
statement applies when d is the common first minimum, as in Lemma 5.2. -/
theorem amplify_order_shells {p d n₀ : ℕ} (O O' : Presentation p)
    (hp : p.Prime) (h100 : 100 < p) (hd : 0 < d) (hsmall : d^4 ≤ p)
    (v v' : Vec) (hv : O.form v v = (d : ℤ)) (hv' : O'.form v' v' = (d : ℤ))
    (hn₀ : n₀ ≤ 6*p) (h₀ : reps O'.B n₀ < reps O.B n₀) :
    (1/2 : ℝ) * Real.sqrt ((p : ℝ)/d) < (strictIndices O O').card := by
  have h := Amplification.amplify (O.datum v) (O'.datum v') hp h100 hd hsmall
    hv hv' (O.gramQuotients hp.pos v hv) (O'.gramQuotients hp.pos v' hv') hn₀
    (by simpa only [O.count_eq, O'.count_eq] using h₀)
  obtain ⟨S, hS, hc⟩ := h
  have hsub : S ⊆ strictIndices O O' := by
    intro n hn
    obtain ⟨h1,h2,hr⟩ := hS n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1,h2⟩, by
      simpa only [O.count_eq, O'.count_eq] using hr⟩
  exact lt_of_lt_of_le (half_sqrt_lt_of_count hd hc) (by exact_mod_cast Finset.card_le_card hsub)

end
end GrossCrossings.Lemma52
