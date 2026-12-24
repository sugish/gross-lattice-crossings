import GrossCrossings.Directional.SignFiberGateSum

/-!
# Row estimates through an arbitrary nonnegative cutoff

A positive cutoff changes the integration endpoint in the existing
combination lemma. At zero both integral terms vanish. For cutoffs
through four we can use a single uniform collision budget.
-/

namespace GrossCrossings.Directional.SignFiberGateCutSum

open Real MeasureTheory Finset SignFiberPins SignFiberDyadicOverlapIntegral

noncomputable section

def Icut (u Z : ℝ) (f : ℝ → ℝ) := ∫ s in (0 : ℝ)..u*Z, 6*s/π*f s

theorem Icut_four (u : ℝ) (f : ℝ → ℝ) : Icut u 4 f = SignFiberGateSum.I u f := rfl

theorem Icut_eq (u Z : ℝ) (f : ℝ → ℝ) :
    Icut u Z f = SignFiberGateSum.I (u * Z / 4) f := by
  unfold Icut SignFiberGateSum.I
  rw [div_mul_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]

/-- Integrate the union error once and the single-row error once per row. -/
theorem combine {α : Type*} (S : Finset α) (f : α → ℝ → ℝ) (p : ℝ → ℝ)
    {u Z C main e : ℝ} (hu : 0 < u) (hZ : 0 ≤ Z)
    (hf : ∀ i ∈ S, Measurable (f i)) (hb : ∀ i ∈ S, ∀ s, |f i s| ≤ 1)
    (hp : Measurable p) (hp' : ∀ s, |p s| ≤ 1)
    (hc : Icut u Z (fun s => |p s - ∑ i ∈ S, f i s|) ≤ C)
    (he : ∀ i ∈ S, |Icut u Z (f i) - main| ≤ e) :
    |Icut u Z p - S.card * main| ≤ C + S.card * e := by
  rcases hZ.eq_or_lt with h0 | hpos
  · subst Z
    simp [Icut] at hc he ⊢
    have hsum := (abs_sum_le_sum_abs (fun _ : α => main) S).trans (sum_le_sum he)
    simpa [sum_const, nsmul_eq_mul] using hsum.trans (le_add_of_nonneg_left hc)
  · simp only [Icut_eq] at hc he ⊢
    exact SignFiberGateSum.combine S f p (by positivity) hf hb hp hp' hc he

/-- Uniform bound on the normalized collision cap for 0 ≤ Z ≤ 4. -/
theorem cap_normalized_four {ι : Type*} [Fintype ι] [DecidableEq ι] (o : ι)
    {u Z : ℝ} {m j : ℕ} {x : ℝ} (hZ : 0 ≤ Z) (hZ' : Z ≤ 4)
    (hj : Fintype.card ι + j = m) (hx : x ≤ 2) (hu : u^2 = x / (π * 2^(m-1))) :
    cap u Z (pins o).card (Fintype.card ι) ≤
      192 / π^4 * m * 4^4 / ((2 : ℝ)^(m-1) * 2^(2*j)) := by
  refine (cap_normalized (Z := Z) o hj hx hu).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hZ hZ' 4) (by positivity)) (by positivity)

end

end GrossCrossings.Directional.SignFiberGateCutSum
