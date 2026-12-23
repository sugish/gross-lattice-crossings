import GrossCrossings.Directional.SignFiberExperiment
import GrossCrossings.Directional.SignFiberCRT
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Representative independence and simultaneous sign reversal

A disk test uses both signed coordinates of a label. Each coordinate is
defined modulo one, even with a nonzero shear. Reversal additionally
requires both coordinates of the common translation to be two-torsion.
-/

namespace GrossCrossings.Directional.SignFiberFlip

open SignFiberExperiment SignFiberMetric SignFiberCRT SignQuadruples
noncomputable section

variable {s β a b a' b' u : ℝ}

private theorem diff_int (h : (↑a : AddCircle (1 : ℝ)) = ↑a') : ∃ i : ℤ, (i : ℝ) = a - a' := by
  have he : (↑(a - a') : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at he
  simpa only [zsmul_eq_mul, mul_one] using he

private theorem hit_of_coe (ha : (↑a : AddCircle (1 : ℝ)) = ↑a')
    (hb : (↑b : AddCircle (1 : ℝ)) = ↑b') : Hit s β a b u → Hit s β a' b' u := by
  obtain ⟨r,hr⟩ := diff_int ha
  obtain ⟨t,ht⟩ := diff_int hb
  rintro ⟨i,j,h⟩
  refine ⟨i-r, j-t, ?_⟩
  rw [Int.cast_sub, Int.cast_sub, hr, ht,
    show a' - (i - (a - a')) = a - i by ring,
    show b' - (j - (b - b')) = b - j by ring]
  exact h

/-- Integer translations in the two basis coordinates are independent. -/
theorem hit_congr (ha : (↑a : AddCircle (1 : ℝ)) = ↑a')
    (hb : (↑b : AddCircle (1 : ℝ)) = ↑b') : Hit s β a b u ↔ Hit s β a' b' u :=
  ⟨hit_of_coe ha hb, hit_of_coe ha.symm hb.symm⟩

private theorem reverse_hit : Hit s β a b u → Hit s β (-a) (-b) u := by
  rintro ⟨i,j,h⟩
  refine ⟨-i,-j,?_⟩
  rw [Int.cast_neg, Int.cast_neg,
    show -a - -↑i = -(a - i) by ring,
    show -b - -↑j = -(b - j) by ring]
  unfold length at h ⊢
  simpa only [mul_neg, ← neg_add, neg_div, neg_sq] using h

/-- The shear is unchanged when both coordinates are reversed together. -/
theorem hit_neg : Hit s β (-a) (-b) u ↔ Hit s β a b u :=
  ⟨fun h => by simpa only [neg_neg] using reverse_hit h, reverse_hit⟩

variable {Ω : Type*} {m : ℕ}

/-- Identify the two conventions for signed sums, before reducing modulo one. -/
theorem signed_eq_smul (σ : Row m) (x : Fin (m+1) → Ω → ℝ) (ω : Ω) :
    signed σ x ω = ∑ i, sign (σ i) • x i ω := by
  refine Finset.sum_congr rfl fun i _ => ?_
  cases σ i <;> simp [sign]

/-- The circle coordinate of the real representative used in the experiment. -/
theorem signed_circle (t : ℝ) (σ : Row m) (x : Fin (m+1) → Ω → ℝ) (ω : Ω) :
    (↑(t + signed σ x ω) : AddCircle (1 : ℝ)) =
      vertical (↑t : AddCircle (1 : ℝ)) (fun i => ↑(x i ω)) σ := by
  rw [signed_eq_smul, AddCircle.coe_add, vertical]
  congr 1
  exact map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
    (fun i => sign (σ i) • x i ω) Finset.univ

variable [MeasurableSpace Ω] (E : Sample Ω m) (σ : Row m) (ω : Ω)

/-- A real representative of each signed circle coordinate suffices. This
step needs neither torsion of the shift nor assumptions on the input law. -/
theorem pass_iff_hit {a b : ℝ}
    (ha : (↑a : AddCircle (1 : ℝ)) = vertical (↑(E.t₁ ω)) (fun i => ↑(E.a i ω)) σ)
    (hb : (↑b : AddCircle (1 : ℝ)) = vertical (↑(E.t₂ ω)) (fun i => ↑(E.b i ω)) σ) :
    pass E σ ω ↔ Hit (E.s ω) (E.β ω) a b E.u :=
  hit_congr ((signed_circle _ σ E.a ω).trans ha.symm)
    ((signed_circle _ σ E.b ω).trans hb.symm)

/-- The normalized sign label and its simultaneous reversal have the
same closed-disk test at every sample satisfying the shift hypotheses. -/
theorem pass_flip
    (h₁ : (2 : ℕ) • (↑(E.t₁ ω) : AddCircle (1 : ℝ)) = 0)
    (h₂ : (2 : ℕ) • (↑(E.t₂ ω) : AddCircle (1 : ℝ)) = 0) :
    pass E (SignFiberCRT.flip σ) ω ↔ pass E σ ω := by
  refine (pass_iff_hit E (SignFiberCRT.flip σ) ω
    (a := -(E.t₁ ω + signed σ E.a ω)) (b := -(E.t₂ ω + signed σ E.b ω)) ?_ ?_).trans hit_neg
  · rw [AddCircle.coe_neg, signed_circle, vertical_flip _ h₁]
  · rw [AddCircle.coe_neg, signed_circle, vertical_flip _ h₂]

omit [MeasurableSpace Ω] in
private theorem sum_congr_circle (t : Ω → ℝ) (x : Fin (m+1) → Ω → ℝ)
    (c : ℝ) (f : Fin (m+1) → ℝ)
    (hc : (↑c : AddCircle (1 : ℝ)) = ↑(t ω))
    (hf : ∀ i, (↑(f i) : AddCircle (1 : ℝ)) = ↑(x i ω)) :
    (↑(c + ∑ i, sign (σ i) • f i) : AddCircle (1 : ℝ)) =
      vertical (↑(t ω) : AddCircle (1 : ℝ)) (fun i => ↑(x i ω)) σ := by
  have h := signed_circle c σ (fun i _ => f i) ω
  rw [signed_eq_smul] at h
  simpa only [hc, hf] using h

/-- The pointwise inputs and the shift may all be replaced by independent
representatives. In particular the test accepts a lift of each grid residue. -/
theorem pass_iff_coords (t₁ t₂ : ℝ) (a b : Fin (m+1) → ℝ)
    (ht₁ : (↑t₁ : AddCircle (1 : ℝ)) = ↑(E.t₁ ω))
    (ht₂ : (↑t₂ : AddCircle (1 : ℝ)) = ↑(E.t₂ ω))
    (ha : ∀ i, (↑(a i) : AddCircle (1 : ℝ)) = ↑(E.a i ω))
    (hb : ∀ i, (↑(b i) : AddCircle (1 : ℝ)) = ↑(E.b i ω)) :
    pass E σ ω ↔ Hit (E.s ω) (E.β ω)
      (t₁ + ∑ i, sign (σ i) • a i) (t₂ + ∑ i, sign (σ i) • b i) E.u :=
  pass_iff_hit E σ ω (sum_congr_circle σ ω E.t₁ E.a t₁ a ht₁ ha)
    (sum_congr_circle σ ω E.t₂ E.b t₂ b ht₂ hb)

end

end GrossCrossings.Directional.SignFiberFlip
