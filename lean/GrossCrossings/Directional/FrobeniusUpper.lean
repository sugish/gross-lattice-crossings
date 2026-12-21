import GrossCrossings.Directional.FrobeniusGap
import GrossCrossings.Directional.FrobeniusPhase

/-!
# From a small nonzero character to the upper Frobenius inequality

Only the finite Fourier conclusion is supplied as an input. Integer widths,
the excluded residue and the small-budget case are handled here.
-/

open GrossCrossings.Directional.FrobeniusWitness
open GrossCrossings.Directional.FrobeniusGap
open GrossCrossings.Directional.FrobeniusPhase (phase)

namespace GrossCrossings.Directional.FrobeniusUpper

variable {ι : Type*} [Fintype ι] {a : ι → ℕ} {q h K : ℕ} {L : ℝ}

/-- The Fourier argument needs only the missing fiber and positive widths. -/
def FourierInput (a : ι → ℕ) (q h : ℕ) : Prop :=
  ∀ N : ι → ℕ, (∀ i, 0 < N i) →
    (∀ u, X a q h N u ≠ (f a q : ZMod q)) →
    ∃ t : ZMod q, t ≠ 0 ∧ ∀ i, |phase a N t i| ≤ 50

/-- A multiplier strictly between zero and the modulus cannot give
an identically zero relation on a primitive tuple. -/
theorem relation_nonzero (hp : Primitive a q) {u : ℕ} (hu : 1 ≤ u) (huq : u < q)
    (b : ι → ℤ) :
    ∃ i, (u : ℤ) * a i - (q : ℤ) * b i ≠ 0 := by
  by_contra! h
  have hi (i : ι) : q ∣ u * a i := by
    have hd : (q : ℤ) ∣ ((u * a i : ℕ) : ℤ) := by
      refine ⟨b i, ?_⟩
      rw [Nat.cast_mul]
      exact sub_eq_zero.mp (h i)
    exact_mod_cast hd
  have hsum : q ∣ Finset.univ.gcd (fun i => u * a i) :=
    Finset.dvd_gcd fun i _ => hi i
  rw [Finset.gcd_mul_left, normalize_eq] at hsum
  have hc : q.Coprime (Finset.univ.gcd a) := primitive_iff.mp hp
  exact huq.not_ge (Nat.le_of_dvd hu (hc.dvd_of_dvd_mul_right hsum))

variable [Nonempty ι]

/-- The simultaneous approximation valid for any positive budget up to the gap. -/
theorem short_relation (hp : Primitive a q) (hq : 1 < q)
    (ha : ∀ i, 0 < a i) (haq : ∀ i, a i ≤ q)
    (hh : 0 < h) (hK : K = 2 * h * Fintype.card ι)
    (hFourier : FourierInput a q h) (hL : 0 < L) (hLf : L ≤ f a q) :
    ∃ u : ℕ, 1 ≤ u ∧ u < q ∧ ∃ b : ι → ℤ, ∀ i,
      |(u : ℝ) / q * a i - (b i : ℝ)| ≤ 100 * (K : ℝ) / L * a i := by
  have hq' : 0 < q := by omega
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq'
  have hk : 0 < K := by rw [hK]; exact Nat.mul_pos (by positivity) Fintype.card_pos
  rcases le_total L (2 * (K : ℝ) * q) with hlo | hhi
  · refine ⟨1, le_rfl, hq, fun _ => 0, fun i => ?_⟩
    rw [Nat.cast_one, Int.cast_zero, sub_zero, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [div_le_div_iff₀ hqR hL]
    have hpos : (0 : ℝ) < K * (q : ℝ) := by positivity
    linarith only [hlo, hpos]
  · have hwidth := widths_lower hk ha haq hhi
    obtain ⟨t, ht, hphase⟩ := hFourier (widths a K L) (fun i => (hwidth i).1)
      (X_ne_f_floor hp hq' ha hh hK hL hLf)
    refine FrobeniusPhase.short_real_relation hq' a (widths a K L) t ht hphase
      hL (Nat.cast_nonneg K) ?_
    intro i
    have hi := ha i
    have hb := (div_le_iff₀ (by positivity : 0 < 2 * (K : ℝ) * a i)).mp (hwidth i).2
    calc
      _ ≤ _ := hb
      _ = _ := by ring

/-- The upper width bound, conditional only on the stated Fourier input. -/
theorem f_mul_D_le (hp : Primitive a q) (hq : 1 < q)
    (ha : ∀ i, 0 < a i) (haq : ∀ i, a i ≤ q)
    (hh : 0 < h) (hK : K = 2 * h * Fintype.card ι)
    (hFourier : FourierInput a q h) :
    (f a q : ℝ) * D a q ≤ 100 * (K : ℝ) * q := by
  have hf : 0 < f a q := by
    change 1 ≤ f a q
    apply gap_le hp
    rintro ⟨x, t, _, ht, he⟩
    have hmin : q ≤ q*t := Nat.le_mul_of_pos_right _ ht
    omega
  have hpos := Nat.cast_pos (α := ℝ) |>.mpr hf
  obtain ⟨u, hu, huq, b, hb⟩ := short_relation hp hq ha haq hh hK hFourier hpos le_rfl
  let w : ι → ℤ := fun i => (u : ℤ) * a i - (q : ℤ) * b i
  have hw : w ∈ relations a q := by
    refine ⟨relation_nonzero hp hu huq b, (u : ℤ), fun i => ?_⟩
    apply Int.modEq_iff_dvd.mpr
    dsimp [w]
    rw [sub_sub_cancel]
    exact dvd_mul_right _ _
  rw [mul_comm]
  apply (le_div_iff₀ hpos).mp
  apply D_le_of_relation ha hw
  intro i
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hi := hb i
  rw [div_mul_eq_mul_div, div_sub' hqR.ne', abs_div, abs_of_pos hqR,
    div_le_iff₀ hqR] at hi
  dsimp [w]
  push_cast
  exact hi.trans_eq (by ring)

end GrossCrossings.Directional.FrobeniusUpper
