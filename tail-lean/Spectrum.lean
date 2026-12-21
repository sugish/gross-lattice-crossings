import Height24
import CoeffBin
import GlueSeries

/-!
# A common noncentral spectrum for the Gross sums

An integer ceiling gives a finite superset. The real cutoff is imposed
after taking distinct ordinates, so no rounding enters the series.
-/

noncomputable section
namespace Spectrum

open scoped Classical

def F (r : ℝ) : Finset ℝ :=
  ((Twist17.cuts ⌈r⌉₊).image Complex.im).filter (fun t => |t| ≤ r ∧ t ≠ 0)

/-- The same underlying set of ordinates is used at every real cutoff. -/
theorem mem_iff {r t : ℝ} :
    t ∈ F r ↔ |t| ≤ r ∧ t ≠ 0 ∧
      ∃ z : ℂ, z.im = t ∧ 0 < z.re ∧ z.re < 1 ∧ ∃ χ : GrossTail24.Char24, entireL χ z = 0 := by
  rw [F, Finset.mem_filter]
  constructor
  · rintro ⟨hm,ht,hn⟩
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hm
    obtain ⟨⟨h₀,h₁,_⟩,hχ⟩ := Twist17.memCuts.mp hz
    exact ⟨ht,hn,z,he,h₀,h₁,hχ⟩
  · rintro ⟨ht,hn,z,he,h₀,h₁,hχ⟩
    refine ⟨Finset.mem_image.mpr ⟨z,Twist17.memCuts.mpr ⟨⟨h₀,h₁,?_⟩,hχ⟩,he⟩,ht,hn⟩
    rw [he]
    exact ht.trans (Nat.le_ceil r)

theorem trunc : MovingSeries.Truncations F := by
  intro r t _ hrt
  ext γ
  rw [Finset.mem_filter, mem_iff, mem_iff]
  exact ⟨fun ⟨⟨_,h⟩,hr⟩ => ⟨hr,h⟩, fun ⟨hr,h⟩ => ⟨⟨hr.trans hrt,h⟩,hr⟩⟩

theorem zero (r : ℝ) : 0 ∉ F r := fun h => (mem_iff.mp h).2.1 rfl

theorem mem {T t : ℝ} (hT : 0 < T) (ht : t ∈ Height24.heights T) : t ∈ F (2*T) := by
  obtain ⟨hm,hlo,hhi⟩ := Finset.mem_filter.mp ht
  have hp := hT.trans hlo
  exact Finset.mem_filter.mpr ⟨hm, (abs_of_pos hp).le.trans hhi, hp.ne'⟩

theorem bin {C : ℝ} (hc : 0 ≤ C) (h : CoeffBin.orderBound F C)
    (a : ZMod 24) (d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 25) :
    GlueSeries.BinBound F (CoeffBin.part a d) :=
  ⟨25*C, by positivity, CoeffBin.mass_le h a d hd hd'⟩

end Spectrum
end

#print axioms Spectrum.mem_iff
#print axioms Spectrum.trunc
#print axioms Spectrum.zero
#print axioms Spectrum.mem
#print axioms Spectrum.bin
