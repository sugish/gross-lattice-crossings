import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Two open charts for the action of roots of unity of odd order

The first chart consists of points of strictly maximal real part on their
orbit. A tie forces the p-th power to be real. For odd p, multiplication
by `I` takes nonzero points with real p-th power to points with non-real
p-th power. The orbit of one is reserved for the first chart.
-/

noncomputable section
namespace GrossCrossings.Directional.LensCharts31

open scoped ComplexConjugate

abbrev C (p : ℕ) := ↥(rootsOfUnity p ℂ)

variable {p : ℕ}

def α (c : C p) : ℂ := c.val

theorem α_one : α (1 : C p) = 1 := rfl

theorem α_mul (c d : C p) : α (c * d) = α c * α d := rfl

theorem α_injective : Function.Injective (α (p := p)) := rootsOfUnity.coe_injective

theorem α_ne_zero (c : C p) : α c ≠ 0 := c.val.ne_zero

theorem α_pow (c : C p) : α c ^ p = 1 := (mem_rootsOfUnity' p c.val).mp c.property

variable [NeZero p]

theorem α_norm (c : C p) : ‖α c‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (α_pow c) (NeZero.ne p)

private def sector (p : ℕ) : Set ℂ :=
  {z | z ≠ 0 ∧ ∀ c : C p, c ≠ 1 → (α c * z).re < z.re}

private theorem sector_open : IsOpen (sector p) := by
  have he : sector p = {z : ℂ | z ≠ 0} ∩
      ⋂ c : {c : C p // c ≠ 1}, {z : ℂ | (α c.val * z).re < z.re} := by
    ext z
    simp [sector]
  rw [he]
  refine (isOpen_ne_fun continuous_id continuous_const).inter (isOpen_iInter_of_finite ?_)
  intro c
  exact isOpen_lt (Complex.continuous_re.comp (continuous_const.mul continuous_id))
    Complex.continuous_re

private theorem sector_one : 1 ∈ sector p := by
  refine ⟨one_ne_zero, ?_⟩
  intro c hc
  rw [mul_one, Complex.one_re]
  refine lt_of_le_of_ne ((Complex.re_le_norm (α c)).trans_eq (α_norm c)) ?_
  intro hre
  have him : (α c).im = 0 := Complex.abs_re_eq_norm.mp (by rw [hre, abs_one, α_norm])
  exact hc (α_injective (by rw [α_one]; exact Complex.ext hre him))

omit [NeZero p] in
private theorem sector_unique {z : ℂ} (hz : z ∈ sector p) (c : C p)
    (hc : α c * z ∈ sector p) : c = 1 := by
  by_contra hn
  have h₁ := hz.2 c hn
  have h₂ := hc.2 c⁻¹ (inv_ne_one.mpr hn)
  rw [← mul_assoc, ← α_mul, inv_mul_cancel, α_one, one_mul] at h₂
  exact h₁.not_ge h₂.le

/-- Two distinct points in one orbit with equal real part must be conjugate. -/
private theorem tie {w : ℂ} (hw : w ≠ 0) {c : C p} (hc : c ≠ 1)
    (hre : (α c * w).re = w.re) : α c * w = conj w := by
  have hsq : (α c * w).im ^ 2 = w.im ^ 2 := by
    rw [← Complex.sq_norm_sub_sq_re, ← Complex.sq_norm_sub_sq_re,
      norm_mul, α_norm, one_mul, hre]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with him | him
  · have h : α c * w = w := Complex.ext hre him
    exact (hc (α_injective ((mul_right_cancel₀ hw) (by rw [α_one, one_mul, h])))).elim
  · exact Complex.ext hre him

private theorem sector_cover {z : ℂ} (hz : z ≠ 0) (hn : (z ^ p).im ≠ 0) :
    ∃ c : C p, α c * z ∈ sector p := by
  obtain ⟨c, hmax⟩ := Finite.exists_max (fun c : C p => (α c * z).re)
  have hw := mul_ne_zero (α_ne_zero c) hz
  refine ⟨c, hw, ?_⟩
  intro d hd
  have hle := hmax (d * c)
  rw [α_mul, mul_assoc] at hle
  apply lt_of_le_of_ne hle
  intro hre
  have he := tie hw hd hre
  apply hn
  apply Complex.conj_eq_iff_im.mp
  have hh : conj ((α c * z) ^ p) = (α c * z) ^ p := by
    rw [map_pow, ← he, mul_pow, α_pow, one_mul]
  rwa [mul_pow, α_pow, one_mul] at hh

/-- The strict sector and the rotated sector with the orbit of one removed. -/
def U (p : ℕ) [NeZero p] (i : Fin 2) : Set ℂ :=
  if i = 0 then sector p else {z | Complex.I * z ∈ sector p ∧ z ^ p ≠ 1}

theorem isOpen_U (p : ℕ) [NeZero p] (i : Fin 2) : IsOpen (U p i) := by
  unfold U
  split
  · exact sector_open
  · exact (sector_open.preimage (continuous_const.mul continuous_id)).inter
      (isOpen_ne_fun (continuous_id.pow p) continuous_const)

theorem zero_notMem (p : ℕ) [NeZero p] (i : Fin 2) : 0 ∉ U p i := by
  unfold U
  split
  · exact fun h => h.1 rfl
  · exact fun h => h.1.1 (mul_zero _)

theorem one_mem : 1 ∈ U p 0 := sector_one

theorem cover (ho : Odd p) (z : ℂ) (hz : z ≠ 0) : ∃ i : Fin 2, ∃ c : C p, α c * z ∈ U p i := by
  by_cases h₁ : z ^ p = 1
  · let c : C p := rootsOfUnity.mkOfPowEq z h₁
    refine ⟨0, c⁻¹, ?_⟩
    change α c⁻¹ * α c ∈ U p 0
    rw [← α_mul, inv_mul_cancel, α_one]
    exact one_mem
  by_cases him : (z ^ p).im = 0
  · have hn : ((Complex.I * z) ^ p).im ≠ 0 := by
      intro h
      have he := Complex.conj_eq_iff_im.mpr h
      rw [mul_pow, map_mul, map_pow, Complex.conj_I, ho.neg_pow,
        Complex.conj_eq_iff_im.mpr him, neg_mul] at he
      exact (mul_ne_zero (pow_ne_zero p Complex.I_ne_zero) (pow_ne_zero p hz))
        (neg_eq_self.mp he)
    obtain ⟨c, hc⟩ := sector_cover (mul_ne_zero Complex.I_ne_zero hz) hn
    refine ⟨1, c, ?_⟩
    change Complex.I * (α c * z) ∈ sector p ∧ (α c * z) ^ p ≠ 1
    rw [mul_left_comm, mul_pow, α_pow, one_mul]
    exact ⟨hc, h₁⟩
  obtain ⟨c, hc⟩ := sector_cover hz him
  exact ⟨0, c, hc⟩

theorem unique (i : Fin 2) (z : ℂ) (hz : z ∈ U p i) (c : C p) (hc : α c * z ∈ U p i) :
    c = 1 := by
  unfold U at hz hc
  split at hz
  · rename_i h
    rw [if_pos h] at hc
    exact sector_unique hz c hc
  · rename_i h
    rw [if_neg h] at hc
    exact sector_unique hz.1 c (by rw [mul_left_comm]; exact hc.1)

theorem root (i : Fin 2) (c : C p) (hc : α c ∈ U p i) : c = 1 := by
  unfold U at hc
  split at hc
  · exact sector_unique sector_one c (by rwa [mul_one])
  · exact (hc.2 (α_pow c)).elim

end GrossCrossings.Directional.LensCharts31
