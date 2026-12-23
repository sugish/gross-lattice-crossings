import GrossCrossings.Directional.SignFiberDyadicChebyshev
import GrossCrossings.Directional.SignFiberDyadicJensen
import GrossCrossings.Directional.SignFiberRetilt

/-!
# Uniform block masses at an integer tilted mean

There is no central limit assumption here. Two small changes of weight
place the mean inside two prescribed blocks. Their original probabilities
have absolute positive lower bounds by the change-of-measure inequality.
The constants are chosen for a short proof, not for numerical efficiency.
-/

namespace GrossCrossings.Directional.SignFiberDyadicBlocks

open Real Finset SignFiberTilt SignFiberDyadicTilt SignFiberRetilt
noncomputable section

variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {N : ι → ℝ}
  {w σ : ℝ} {n k : ℕ}

def massFloor := exp (-(45 * 40)) * (1/2)

theorem massFloor_pos : 0 < massFloor := by unfold massFloor; positivity

theorem blocks (hN : ∀ i ∈ I, 0 < N i) (hw : 0 < w)
    (ha : A I N w = k) (hv : V I N w = σ^2)
    (hs : 4000 ≤ σ) (hn : (n:ℝ) ≤ σ) (hn' : σ ≤ 101/100 * n) :
    SignFiberDyadicLocal.Blocks (q I N w) k (10*n) massFloor := by
  have hs' : 0 < σ := by linarith
  have hp : ∀ t : ℝ, ∀ i ∈ I, 0 ≤ prob N (exp t*w) i ∧ prob N (exp t*w) i ≤ 1 := by
    intro t i hi
    have hi' := hN i hi
    unfold prob
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have hk' : σ^2 ≤ (k:ℝ) := by
    rw [← hv, ← ha]
    refine sum_le_sum fun i hi => ?_
    nlinarith [sq_nonneg (prob N w i)]
  have hk : 45*n ≤ k := by
    have hi : 45*(n:ℝ) ≤ k := by nlinarith
    exact_mod_cast hi
  have hN' : ∀ i ∈ I, 0 ≤ N i := fun i hi => (hN i hi).le
  have hn0 : 0 < (n:ℝ) := by linarith
  have hc : 40/σ ≤ 1/100 := (div_le_iff₀ hs').mpr (by linarith)
  have he : 40/σ * σ^2 = 40*σ := by field_simp
  have ht : |40/σ| = 40/σ := abs_of_pos (by positivity)
  have ht' : |-(40/σ)| = 40/σ := by rw [abs_neg, ht]
  have hb (x : ℕ) : ∑ j ∈ Ico x (x+10*n), q I N w j =
      ∑ j ∈ range (10*n), q I N w (x+j) := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine ⟨Nat.mul_pos (by decide) (by exact_mod_cast hn0), ?_, ?_⟩
  · refine ⟨k-45*n, by omega, ?_⟩
    rw [← hb]
    obtain ⟨hV,hA⟩ := bounds I N hN hw (ht'.le.trans hc)
    rw [hv] at hV
    rw [ha, hv, ht', neg_mul, he, sub_neg_eq_add, mul_div_cancel_left₀ _ (by norm_num)] at hA
    apply SignFiberDyadicJensen.block hN' hw (show (0:ℝ) ≤ 45 by norm_num) hs' ht'.le
    · intro j hj
      rw [← A, ha]
      obtain ⟨hl,hu⟩ := mem_Ico.mp hj
      have h1 : k ≤ j + 45*n := by omega
      have h2 : j ≤ k := by omega
      have g1 : (k:ℝ) ≤ j + 45*(n:ℝ) := by exact_mod_cast h1
      have g2 : (j:ℝ) ≤ k := by exact_mod_cast h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact SignFiberDyadicChebyshev.left hk hn hn' (hp _) hs' hV hA
  · refine ⟨k+35*n, by omega, ?_⟩
    rw [← hb]
    obtain ⟨hV,hA⟩ := bounds I N hN hw (ht.le.trans hc)
    rw [hv] at hV
    rw [ha, hv, ht, he, mul_div_cancel_left₀ _ (by norm_num)] at hA
    apply SignFiberDyadicJensen.block hN' hw (show (0:ℝ) ≤ 45 by norm_num) hs' ht.le
    · intro j hj
      rw [← A, ha]
      obtain ⟨hl,hu⟩ := mem_Ico.mp hj
      have h1 : j ≤ k + 45*n := by omega
      have h2 : k ≤ j := by omega
      have g1 : (j:ℝ) ≤ k + 45*(n:ℝ) := by exact_mod_cast h1
      have g2 : (k:ℝ) ≤ j := by exact_mod_cast h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact SignFiberDyadicChebyshev.right hn hn' (hp _) hs' hV hA

end
end GrossCrossings.Directional.SignFiberDyadicBlocks
