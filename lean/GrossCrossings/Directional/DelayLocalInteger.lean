import GrossCrossings.Directional.DelayLocalProduct

open Finset
namespace GrossCrossings.Directional.DelayLocalProduct
noncomputable section

variable {ι : Type*} [Fintype ι] (d : ι → ℕ) (χ : ι → ℝ)
    (hc : Pairwise (fun i j => Nat.Coprime (d i) (d j)))
    {F : ℕ} (hF : Nat.Coprime F (∏ i, d i))

/-- Actual integer divisibility tests give exactly the zero-coordinate
weight, without requiring a choice of representative for n. -/
theorem rho_int (n : ℤ) :
    rho d χ hc (n : ZMod (∏ i, d i)) =
      nu χ (univ.filter (fun i => (d i : ℤ) ∣ n)) := by
  unfold rho
  congr 1
  ext i
  simp [ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem selected_int (n : ℤ) :
    selected d χ hc hF (n : ZMod (F * ∏ i, d i)) =
      if (F : ℤ) ∣ n then nu χ (univ.filter (fun i => (d i : ℤ) ∣ n)) else 0 := by
  simp [selected, ZMod.intCast_zmod_eq_zero_iff_dvd, rho_int]

end
end GrossCrossings.Directional.DelayLocalProduct
