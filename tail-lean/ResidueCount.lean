import Multiplicity24
import FourRoots
import Phase35
import FibreCount

/-!
# The finite obstruction to a vanishing four-scale residue

There is no independence condition on the heights of zeros. Even coincident
zeros are included through their full integer multiplicities.
-/
noncomputable section
namespace ResidueCount
open GrossSeries24 GrossTail24 Multiplicity24 Filter
open Classical

def b (t : ℝ) := four coeff (point t)

theorem phase_norm (d : ℕ) (t : ℝ) : ‖phase d t‖ = 1 := by
  simp only [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, sub_zero, Real.exp_zero]

theorem vanishes_of {t : ℝ} {v : Fin 4 → ℤ} (hm : m t = v) (h : b t = 0) :
    FourRoots.vanishes v (phase 5 t) (phase 3 t) := by
  subst v
  exact (vanishing t).mp h

theorem fibre (s : Finset ℝ) (v : Fin 4 → ℤ) (hv : v 0 ≠ 0) :
    (s.filter (fun t => m t = v ∧ b t = 0)).card ≤ 4 := by
  let S := s.filter (fun t => m t = v ∧ b t = 0)
  have H (t : ℝ) (ht : t ∈ S) : FourRoots.vanishes v (phase 5 t) (phase 3 t) := by
    obtain ⟨_, hm, hb⟩ := Finset.mem_filter.mp ht
    exact vanishes_of hm hb
  refine le_trans (Finset.card_le_card_of_injOn (phase 5) ?_ ?_)
    (FourRoots.card_candidates v)
  · exact fun t ht => FourRoots.mem_candidates hv (phase_norm _ _) (phase_norm _ _) (H t ht)
  · intro t ht u hu e
    have H' : FourRoots.vanishes v (phase 5 t) (phase 3 u) := e.symm ▸ H u hu
    have h3 := FourRoots.unique_w hv (H t ht) H'
    apply Phase35.phase_injective
    change (phase 5 t, phase 3 t) = (phase 5 u, phase 3 u)
    rw [e, h3]

theorem finite_bound (s : Finset ℝ) (M : ℕ)
    (hm : ∀ γ ∈ s, ∀ i, |m γ i| ≤ (M : ℤ)) :
    |∑ γ ∈ s, m γ 0| ≤
      (M : ℤ) * (4 * (2 * (M : ℤ) + 1)^4 + (s.filter (fun γ => b γ ≠ 0)).card) :=
  by
    have h := FibreCount.finite_bound s m b M hm (by
      intro v hv
      convert fibre s v hv using 1
      congr! 6)
    exact h

theorem many (s : ℝ → Finset ℝ) (K c : ℝ) (hK : 0 < K) (hc : 0 < c)
    (hm : ∀ᶠ T : ℝ in atTop, ∀ γ ∈ s T, ∀ i, |(m γ i : ℝ)| ≤ K * Real.log T)
    (hs : ∀ᶠ T : ℝ in atTop, c * T ≤ |∑ γ ∈ s T, (m γ 0 : ℝ)|) :
    ∀ᶠ T : ℝ in atTop, c * T / (2 * K * Real.log T) ≤
      (((s T).filter (fun γ => b γ ≠ 0)).card : ℝ) :=
  by
    have h := FibreCount.eventually_many s m b K c hK hc hm
      (Eventually.of_forall (fun T => by
        intro v hv
        convert fibre (s T) v hv using 1
        congr! 6)) hs
    exact h

theorem many_theta (s : ℝ → Finset ℝ) (K c : ℝ) (hK : 0 < K) (hc : 0 < c)
    (hm : ∀ᶠ T : ℝ in atTop, ∀ γ ∈ s T, ∀ i, |(m γ i : ℝ)| ≤ K * Real.log T)
    (hs : ∀ᶠ T : ℝ in atTop, c * T ≤ |∑ γ ∈ s T, (m γ 0 : ℝ)|) :
    sSup (Complex.re '' unequal) = 1 / 2 := by
  obtain ⟨T,h,ht⟩ := ((many s K c hK hc hm hs).and (eventually_gt_atTop 1)).exists
  have hl := Real.log_pos ht
  have hpos : 0 < c * T / (2 * K * Real.log T) := by
    have : 0 < T := by linarith
    positivity
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp (hpos.trans_le h))
  exact theta_of_amplitude ((vanishing t).not.mp (Finset.mem_filter.mp ht).2)

end ResidueCount
end
#print axioms ResidueCount.fibre
#print axioms ResidueCount.finite_bound
#print axioms ResidueCount.many
#print axioms ResidueCount.many_theta
