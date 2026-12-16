import GrossCrossings.Directional.AxisBound

/-!
# Finite separation above the 7/40 cutoff

The estimates are in integers. For a short axis the input is a centered
lift in a tested layer. Producing all relevant lifts from the lattices is
separate from this numerical comparison.
-/

namespace GrossCrossings.Directional

variable {p d h m T D H n U k b W g l t u : ℤ}

/-- Above 720 the long-axis estimate is strictly below 7p/40. -/
theorem effective_long (hp : 3000000000 ≤ p) (hd : 721 ≤ d)
    (hv : 27*d^3 ≤ 256*p^2) (hu : 6*d*(h-d) ≤ (d+36)*p) :
    40*h < 7*p := by
  have hp0 : 0 < p := by omega
  have hd0 : 0 < d := by omega
  have cost : 120*d^2 < (d-720)*p := by
    by_cases hs : d < 1440
    · have h₁ := mul_le_mul (show d ≤ 1440 by omega) (show d ≤ 1440 by omega)
        hd0.le (by decide : (0:ℤ) ≤ 1440)
      have h₂ := mul_le_mul_of_nonneg_right (show 1 ≤ d-720 by omega) hp0.le
      linarith only [hp,h₁,h₂]
    · have h₁ : 240*d < p := by
        by_contra! hbad
        have hd' := hp0.le.trans hbad
        have h₂ := mul_le_mul hbad hbad hp0.le hd'
        have h₃ := mul_le_mul h₂ hbad hp0.le (mul_nonneg hd' hd')
        linarith only [h₃, hv, mul_le_mul_of_nonneg_right hp (sq_nonneg p),
          sq_pos_of_pos hp0]
      have h₂ := mul_le_mul_of_nonneg_right (show d ≤ 2*(d-720) by omega) hp0.le
      linarith only [h₂, mul_lt_mul_of_pos_right h₁ hd0]
  apply lt_of_mul_lt_mul_left _ hd0.le
  linarith only [cost,hu]

theorem effective_long_axis (hp : 3000000000 ≤ p) (hd : 721 ≤ d)
    (a : AxisData p d k b W g l t u) (hg : d ≤ g) (w : AxisWitness h d k g l t) :
    40*h < 7*p :=
  effective_long hp hd (a.volume hg) (axis_bound_36 a (by omega) le_rfl w)

/-- A lift at layer m on a short axis, with its signed residue T. -/
structure SmallLift (p d m T h : ℤ) : Prop where
  pos : 0 < d
  short : d ≤ 720
  norm : d*h = 4*m*p + T^2
  error : 32*T^2 < d^3

/-- Centering a residue modulo d·j with j² ≤ m gives the error bound. -/
theorem SmallLift.of_center {j : ℤ}
    (hd : 0 < d) (hsize : d ≤ 720) (he : d*h = 4*m*p + T^2)
    (hj : j^2 ≤ m) (hm : 8*m < d) (hc : 2*|T| ≤ d*j) :
    SmallLift p d m T h := by
  have ht : 0 ≤ 2*|T| := by positivity
  have hsq := mul_le_mul hc hc ht (ht.trans hc)
  have hsq' : 4*T^2 ≤ d^2*j^2 := by
    rcases le_total T 0 with h|h
    · rw [abs_of_nonpos h] at hsq
      linarith only [hsq]
    · rw [abs_of_nonneg h] at hsq
      linarith only [hsq]
  have hj' : 8*j^2 < d := by linarith only [hj,hm]
  exact ⟨hd,hsize,he, by linarith only [hsq', mul_lt_mul_of_pos_left hj' (sq_pos_of_pos hd)]⟩

private theorem SmallLift.budget (a : SmallLift p d m T h) : 32*T^2 < 720^3 := by
  have h₁ := mul_le_mul a.short a.short a.pos.le (by decide : (0:ℤ) ≤ 720)
  have h₂ := mul_le_mul h₁ a.short a.pos.le (by decide : (0:ℤ) ≤ 720*720)
  linarith only [h₂,a.error]

/-- For distinct slopes the unscaled integral gap is at least one.
The smaller slope cannot overtake the larger through its correction. -/
theorem SmallLift.compare (a : SmallLift p d m T h) (b : SmallLift p D n U H)
    (hp : 3000000000 ≤ p) (hs : m*D < n*d) : h < H := by
  have ht : D*T^2 < 4*p := by
    linarith only [hp, a.budget, mul_le_mul_of_nonneg_right b.short (sq_nonneg T)]
  have gap := mul_le_mul_of_nonneg_right (show m*D + 1 ≤ n*d by omega)
    (show 0 ≤ p by omega)
  apply lt_of_mul_lt_mul_left _ (mul_pos a.pos b.pos).le
  linarith only [ht,gap, congrArg (fun x : ℤ => D*x) a.norm,
    congrArg (fun x : ℤ => d*x) b.norm, mul_nonneg a.pos.le (sq_nonneg U)]

/-- Exact ordering also handles ties of the main slopes. -/
theorem SmallLift.compare_iff (a : SmallLift p d m T h) (b : SmallLift p D n U H)
    (hp : 3000000000 ≤ p) :
    h < H ↔ m*D < n*d ∨ (m*D = n*d ∧ D*T^2 < d*U^2) := by
  rcases lt_trichotomy (m*D) (n*d) with h₁|h₁|h₁
  · exact iff_of_true (a.compare b hp h₁) (Or.inl h₁)
  · have he : d*D*(h-H) = D*T^2 - d*U^2 := by
      linarith only [congrArg (fun x : ℤ => D*x) a.norm,
        congrArg (fun x : ℤ => d*x) b.norm, congrArg (fun x : ℤ => x*p) h₁]
    constructor
    · intro hl
      exact Or.inr ⟨h₁,by linarith only [he,
        mul_neg_of_pos_of_neg (mul_pos a.pos b.pos) (sub_neg.mpr hl)]⟩
    · rintro (h₀|⟨_,h₀⟩)
      · exact ((ne_of_lt h₀) h₁).elim
      · apply lt_of_mul_lt_mul_left _ (mul_pos a.pos b.pos).le
        linarith only [he,h₀]
  · have h₂ := b.compare a hp h₁
    omega

theorem SmallLift.equal_iff (a : SmallLift p d m T h) (b : SmallLift p D n U H)
    (hp : 3000000000 ≤ p) :
    h = H ↔ m*D = n*d ∧ D*T^2 = d*U^2 := by
  have h₁ := a.compare_iff b hp
  have h₂ := b.compare_iff a hp
  omega

/-- A slope below 7/40 remains strictly below. At slope exactly 7/40
a nonzero correction moves the value to the upper side. -/
theorem SmallLift.cutoff (a : SmallLift p d m T h) (hp : 3000000000 ≤ p) :
    (40*h < 7*p ↔ 160*m < 7*d) ∧
    (40*h = 7*p ↔ 160*m = 7*d ∧ T = 0) ∧
    (7*p < 40*h ↔ 7*d < 160*m ∨ (160*m = 7*d ∧ T ≠ 0)) := by
  have hlo : 160*m < 7*d → 40*h < 7*p := by
    intro hs
    apply lt_of_mul_lt_mul_left _ a.pos.le
    have gap := mul_le_mul_of_nonneg_right (show 160*m + 1 ≤ 7*d by omega)
      (show 0 ≤ p by omega)
    linarith only [gap, a.norm, a.budget, hp]
  have hhi : 7*d < 160*m → 7*p < 40*h := by
    intro hs
    apply lt_of_mul_lt_mul_left _ a.pos.le
    linarith only [mul_lt_mul_of_pos_right hs (show 0 < p by omega),
      a.norm, sq_nonneg T]
  rcases lt_trichotomy (160*m) (7*d) with h₁|h₁|h₁
  · have := hlo h₁
    omega
  · have ht := congrArg (fun x : ℤ => x*p) h₁
    by_cases hT : T = 0
    · have : 40*h = 7*p := by
        apply mul_left_cancel₀ a.pos.ne'
        linarith only [a.norm, ht, show T^2 = 0 by simp [hT]]
      omega
    · have : 7*p < 40*h := by
        apply lt_of_mul_lt_mul_left _ a.pos.le
        linarith only [a.norm,ht,sq_pos_of_ne_zero hT]
      omega
  · have := hhi h₁
    omega

end GrossCrossings.Directional
