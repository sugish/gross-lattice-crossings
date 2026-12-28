import GrossCrossings.Directional.PartnerDecay

/-!
# Pointwise decay on each partner shell

Use a compactly supported smooth test. The weighted Fourier bounds
are obtained for the exact transform in PartnerShell.
-/
noncomputable section
namespace GrossCrossings.Directional.PartnerDecay
open MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff

/-- Uniform control of every polynomial weight on the Fourier transform. -/
theorem rapid {ψ : ℝ → ℝ} (hc : HasCompactSupport ψ) (hs : ContDiff ℝ ∞ ψ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, (1 + |ξ|)^n * ‖PartnerShell.hat ψ ξ‖ ≤ C := by
  have h₁ : HasCompactSupport (fun x => (ψ x : ℂ)) :=
    hc.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  have h₂ : ContDiff ℝ ∞ (fun x => (ψ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hs
  let f := h₁.toSchwartzMap h₂
  let c : ℝ := 2 ^ n * ((Finset.Iic (n,0)).sup fun m =>
    SchwartzMap.seminorm ℝ m.1 m.2) (𝓕 f)
  refine ⟨max 1 c, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun ξ => ?_⟩
  apply le_trans _ (le_max_right _ _)
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n,0))
    (k := n) (n := 0) le_rfl le_rfl (𝓕 f) ξ
  rw [hat_eq]
  change (1 + |ξ|)^n * ‖𝓕 (f : ℝ → ℂ) ξ‖ ≤ c
  rw [← SchwartzMap.fourier_coe]
  simpa only [c, Real.norm_eq_abs, norm_iteratedFDeriv_zero] using h

/-- Shell k may have lower edge 2^(k-1). The condition includes k = 0
with no lower cutoff and is symmetric in the two signs of the frequency. -/
theorem dyadic {ψ : ℝ → ℝ} (hc : HasCompactSupport ψ) (hs : ContDiff ℝ ∞ ψ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ ξ : ℝ, (2 : ℝ)^k ≤ 2 * (1 + |ξ|) →
      ‖PartnerShell.hat ψ ξ‖^2 ≤ (C / ((2 : ℝ)^n)^k)^2 := by
  obtain ⟨C, hp, h⟩ := rapid hc hs n
  refine ⟨2^n*C, by positivity, fun k ξ hk => ?_⟩
  apply pow_le_pow_left₀ (norm_nonneg _ ) _ 2
  rw [le_div_iff₀ (by positivity), mul_comm, ← pow_mul, mul_comm n k, pow_mul]
  calc
    _ ≤ (2 * (1 + |ξ|))^n * ‖PartnerShell.hat ψ ξ‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk n) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h ξ) (by positivity)

variable {D : ℕ} [NeZero D]

/-- Normalized grid energy of the actual shell of the partner sum. -/
def energy (D : ℕ) [NeZero D] (S : Finset ℕ) (L : Finset ℤ) (b : ℕ)
    (δ : ℝ) (ψ : ℝ → ℝ) (m : ℕ → ℕ) : ℝ :=
  (∑ j : ZMod D, ‖PartnerShell.shell S L b δ ψ m j‖^2) / (D : ℝ)

/-- The arithmetic factor counts modes times the upper bound on a residue fibre.
The constant C is uniform in D and all the shell parameters. -/
theorem shells {ψ : ℝ → ℝ} (hc : HasCompactSupport ψ) (hs : ContDiff ℝ ∞ ψ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : ℕ} [NeZero D] (S : Finset ℕ) (L : Finset ℤ) (b : ℕ)
      (δ : ℝ) (m : ℕ → ℕ) (T B k : ℕ), 1 < D →
      (∀ t ∈ L, t.natAbs ≤ T) → (∀ E ∈ S, ((E : ℤ)-D).natAbs ≤ B) →
      (∀ t ∈ L, t ≠ 0 → (2 : ℝ)^k ≤ 2 * (1 + |δ*t/b|)) →
      energy D S L b δ ψ m ≤
        ((PartnerFibre.bound D T B : ℝ) * ((L.erase 0).card : ℝ)) *
          ((δ/b)^2 * (C / ((2 : ℝ)^n)^k)^2 * ∑ E ∈ S with b ∣ E, (m E : ℝ)^2) := by
  obtain ⟨C,hC,h⟩ := dyadic hc hs n
  refine ⟨C,hC,?_⟩
  intro D _ S L b δ m T B k hd ht he hband
  refine (PartnerShell.shell_bound S L b δ ψ m hd ht he
    (fun t h₁ h₂ => h k _ (hband t h₁ h₂))).trans_eq ?_
  ring

/-- The count and multiplicity may grow together as fast as 16^k.
Third-order decay then bounds the sum of normalized grid norms. -/
theorem series {ψ : ℝ → ℝ} (hc : HasCompactSupport ψ) (hs : ContDiff ℝ ∞ ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : ℕ} [NeZero D] (S : Finset ℕ) (L : ℕ → Finset ℤ) (b : ℕ)
      (δ : ℝ) (m : ℕ → ℕ) (T : ℕ → ℕ) (B : ℕ) (G : ℝ), 1 < D → 0 ≤ G →
      (∀ k, ∀ t ∈ L k, t.natAbs ≤ T k) → (∀ E ∈ S, ((E : ℤ)-D).natAbs ≤ B) →
      (∀ k, ∀ t ∈ L k, t ≠ 0 → (2 : ℝ)^k ≤ 2 * (1 + |δ*t/b|)) →
      (∀ k, (PartnerFibre.bound D (T k) B : ℝ) * (((L k).erase 0).card : ℝ)
        ≤ G * 16^k) →
      let a := fun k => Real.sqrt (energy D S (L k) b δ ψ m)
      Summable a ∧ ∑' k, a k ≤
        2 * Real.sqrt (G * ((δ/b)^2 * C^2 * ∑ E ∈ S with b ∣ E, (m E : ℝ)^2)) := by
  obtain ⟨C,hC,h⟩ := shells hc hs 3
  refine ⟨C,hC,?_⟩
  intro D _ S L b δ m T B G hd hG ht he hband hg a
  let W := G * ((δ/b)^2 * C^2 * ∑ E ∈ S with b ∣ E, (m E : ℝ)^2)
  have hW : 0 ≤ W := by unfold W; positivity
  have hm (k : ℕ) : a k ≤ Real.sqrt W * (1/2 : ℝ)^k := by
    have hi : (16 : ℝ)^k / (((2 : ℝ)^3)^k)^2 = ((1/2 : ℝ)^k)^2 := by
      rw [← pow_mul, mul_comm k 2, pow_mul, ← div_pow, ← pow_mul (1/2 : ℝ), mul_comm k 2, pow_mul (1/2 : ℝ)]
      norm_num
    have hl : energy D S (L k) b δ ψ m ≤ W * ((1/2 : ℝ)^k)^2 := by
      apply (h S (L k) b δ m (T k) B k hd (ht k) he (hband k)).trans
      refine (mul_le_mul_of_nonneg_right (hg k) (by positivity)).trans_eq ?_
      rw [← hi, div_pow]
      unfold W
      ring
    apply (Real.sqrt_le_sqrt hl).trans_eq
    rw [Real.sqrt_mul hW, Real.sqrt_sq (by positivity)]
  have hsum : HasSum (fun k : ℕ => Real.sqrt W * (1/2 : ℝ)^k) (2 * Real.sqrt W) := by
    have hh := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1 : ℝ)/2 < 1)
    rw [show 2 * Real.sqrt W = Real.sqrt W * (1 - 1/2 : ℝ)⁻¹ by ring]
    exact hh.mul_left _
  have ha : Summable a :=
    Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) hm hsum.summable
  exact ⟨ha, (ha.tsum_le_tsum hm hsum.summable).trans_eq hsum.tsum_eq⟩

end GrossCrossings.Directional.PartnerDecay
