import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Finset Filter

/-!
# Transfer from full dyadic intervals to moving subintervals

D is a signed prefix discrepancy. Only its increments are used.
The finite result costs two dyadic telescopes and one coarse interval
at the smallest scale. In the limiting statement the scale estimate
need only hold eventually for each fixed depth. Neither D nor F is
assumed monotone or continuous.
-/

namespace GrossCrossings.Directional.MovingTransfer
noncomputable section

variable {D F : ℝ → ℝ} {P P₀ C B r ε x y : ℝ} {J : ℕ}

private theorem lower_scale (hp : 0 < P) (hmin : P₀ ≤ P/2^J)
    {z : ℝ} (hz : 1 ≤ z) {j : ℕ} (hj : j ≤ J) :
    P₀ ≤ z*P/2^j := by
  calc
    _ ≤ _ := hmin
    _ ≤ P/2^j := div_le_div_of_nonneg_left hp.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hj)
    _ ≤ _ := div_le_div_of_nonneg_right (le_mul_of_one_le_left hp.le hz) (by positivity)

/-- One endpoint, with all J dyadic differences charged at their lower scales. -/
theorem endpoint (hp : 0 < P) (hmin : P₀ ≤ P/2^J) (he : 0 ≤ ε)
    (hd : ∀ X, P₀ ≤ X → |D (2*X) - D X| ≤ ε * F X)
    {z : ℝ} (hz : 1 ≤ z)
    (hscale : ∀ j : ℕ, j ≤ J → F (z*P/2^j) ≤ C*r^j*F P) :
    |D (z*P) - D (z*P/2^J)| ≤ ε*C*(∑ j ∈ range J, r^(j+1))*F P := by
  let d : ℕ → ℝ := fun j => D (z*P/2^j)
  have h₀ : D (z*P) = d 0 := by simp [d]
  rw [h₀, show D (z*P/2^J) = d J by rfl, ← sum_range_sub' d J]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hj' : j+1 ≤ J := mem_range.mp hj
  have h := (hd _ (lower_scale hp hmin hz hj')).trans
    (mul_le_mul_of_nonneg_left (hscale (j+1) hj') he)
  rw [show 2*(z*P/2^(j+1)) = z*P/2^j by rw [pow_succ]; field_simp] at h
  exact h.trans_eq (by ring)

/-- The two endpoints are arbitrary and may move with P. Comparing the
scaled endpoints directly costs only one coarse bound, even if x > 1. -/
theorem dyadic_transfer (hp : 0 < P) (hmin : P₀ ≤ P/2^J) (he : 0 ≤ ε)
    (hb : 0 ≤ B) (hd : ∀ X, P₀ ≤ X → |D (2*X) - D X| ≤ ε * F X)
    (hc : ∀ X, P₀ ≤ X → ∀ z ∈ Set.Icc (1:ℝ) 2, |D (z*X) - D X| ≤ B * F X)
    (hscale : ∀ j : ℕ, j ≤ J → ∀ z ∈ Set.Icc (1:ℝ) 2, F (z*P/2^j) ≤ C*r^j*F P)
    (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2) :
    |D (y*P) - D (x*P)| ≤
      (2*C*ε*(∑ j ∈ range J, r^(j+1)) + B*C*r^J) * F P := by
  have hX : x ∈ Set.Icc (1:ℝ) 2 := ⟨hx,hxy.trans hy⟩
  have hY : y ∈ Set.Icc (1:ℝ) 2 := ⟨hx.trans hxy,hy⟩
  have hxp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hratio : y/x ∈ Set.Icc (1:ℝ) 2 :=
    ⟨(le_div_iff₀ hxp).mpr (by simpa using hxy),
     (div_le_iff₀ hxp).mpr (by linarith only [hx,hy])⟩
  have h₁ := endpoint hp hmin he hd hX.1 (fun j hj => hscale j hj x hX)
  have h₂ := endpoint hp hmin he hd hY.1 (fun j hj => hscale j hj y hY)
  have h₃ := (hc _ (lower_scale hp hmin hx le_rfl) _ hratio).trans
    (mul_le_mul_of_nonneg_left (hscale J le_rfl x hX) hb)
  rw [show y/x*(x*P/2^J) = y*P/2^J by field_simp] at h₃
  rw [abs_sub_comm] at h₁
  exact ((abs_sub_le _ (D (y*P/2^J)) _).trans (add_le_add h₂
    ((abs_sub_le _ (D (x*P/2^J)) _).trans (add_le_add h₃ h₁)))).trans_eq (by ring)

/-- The cost of the two endpoint telescopes stays bounded as J increases. -/
theorem geometric_bound (hr : 0 ≤ r) (hr' : r < 1) (J : ℕ) :
    (∑ j ∈ range J, r^(j+1)) ≤ r/(1-r) := by
  apply (le_div_iff₀ (sub_pos.mpr hr')).mpr
  simp_rw [pow_succ]
  rw [← sum_mul]
  have h := congrArg (fun v : ℝ => r*v) (geom_sum_mul r J)
  linarith only [h, mul_nonneg hr (pow_nonneg hr J)]

/-- First choose the stopping depth, then how small a full-interval
error to ask for. Neither choice depends on P, x or y. -/
private theorem choose_budget (hc : 0 ≤ C) (hr : 0 ≤ r) (hr' : r < 1)
    (B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (J : ℕ) (ε : ℝ), 0 < ε ∧ 2*C*ε*(∑ j ∈ range J, r^(j+1)) + B*C*r^J < δ := by
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul (B*C)
  rw [mul_zero] at hlim
  obtain ⟨J,hJ⟩ := (hlim.eventually_lt_const (half_pos hδ)).exists
  let W := 2*C*(r/(1-r))
  have hw : 0 ≤ W := mul_nonneg (by positivity) (div_nonneg hr (sub_pos.mpr hr').le)
  let ε := (δ/2)/(W+1)
  have he : 0 < ε := by unfold ε; positivity
  have hε : (W+1)*ε = δ/2 := mul_div_cancel₀ _ (by positivity)
  refine ⟨J, ε, he, ?_⟩
  have hs := mul_le_mul_of_nonneg_left (geometric_bound hr hr' J)
    (by positivity : 0 ≤ 2*C*ε)
  have hh : 2*C*ε*(r/(1-r)) = W*ε := by unfold W; ring
  rw [hh] at hs
  linarith only [hJ,hs,hε,he]

/-- Uniform little-o on every moving subinterval, in epsilon form.
For the scale hypothesis the threshold may depend on each fixed j.
In particular the exponent r = 2^(-1/2) is admissible. -/
theorem indexed_uniform_transfer {ι : Type*} (D : ι → ℝ → ℝ) (hF : ∀ᶠ P in atTop, 0 < F P)
    (hc : 0 ≤ C) (hb : 0 ≤ B) (hr : 0 ≤ r) (hr' : r < 1)
    (hfull : ∀ ε : ℝ, 0 < ε → ∀ᶠ P in atTop, ∀ i, |D i (2*P) - D i P| ≤ ε * F P)
    (hcoarse : ∀ᶠ P in atTop, ∀ i, ∀ z ∈ Set.Icc (1:ℝ) 2, |D i (z*P) - D i P| ≤ B * F P)
    (hscale : ∀ j : ℕ, ∀ᶠ P in atTop, ∀ z ∈ Set.Icc (1:ℝ) 2,
      F (z*P/2^j) ≤ C*r^j*F P) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ P in atTop, ∀ i, ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ 2 →
      |D i (y*P) - D i (x*P)| ≤ δ * F P := by
  intro δ hδ
  obtain ⟨J,ε,he,hε⟩ := choose_budget hc hr hr' B hδ
  obtain ⟨P₀,h₀⟩ := eventually_atTop.mp ((hfull ε he).and hcoarse)
  have hm : ∀ᶠ P in atTop, ∀ j ∈ range (J+1), ∀ z ∈ Set.Icc (1:ℝ) 2,
      F (z*P/2^j) ≤ C*r^j*F P := by
    exact (eventually_all_finset _).mpr (fun j _ => hscale j)
  filter_upwards [eventually_gt_atTop (0:ℝ),hF,hm,eventually_ge_atTop (P₀*2^J)]
    with P hp hfp hs ht
  intro i x y hx hxy hy
  have hmin : P₀ ≤ P/2^J := (le_div_iff₀ (by positivity)).mpr ht
  exact (dyadic_transfer hp hmin he.le hb (fun X h => (h₀ X h).1 i)
    (fun X h => (h₀ X h).2 i) (fun j hj => hs j (mem_range.mpr (Nat.lt_succ_of_le hj)))
    hx hxy hy).trans (mul_le_mul_of_nonneg_right hε.le hfp.le)

/-- The single-discrepancy specialization. -/
theorem uniform_transfer (hF : ∀ᶠ P in atTop, 0 < F P)
    (hc : 0 ≤ C) (hb : 0 ≤ B) (hr : 0 ≤ r) (hr' : r < 1)
    (hfull : ∀ ε : ℝ, 0 < ε → ∀ᶠ P in atTop, |D (2*P) - D P| ≤ ε * F P)
    (hcoarse : ∀ᶠ P in atTop, ∀ z ∈ Set.Icc (1:ℝ) 2, |D (z*P) - D P| ≤ B * F P)
    (hscale : ∀ j : ℕ, ∀ᶠ P in atTop, ∀ z ∈ Set.Icc (1:ℝ) 2,
      F (z*P/2^j) ≤ C*r^j*F P) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ P in atTop, ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ 2 →
      |D (y*P) - D (x*P)| ≤ δ * F P := by
  intro δ hδ
  have h := indexed_uniform_transfer (fun _ : Unit => D) hF hc hb hr hr'
    (fun ε he => (hfull ε he).mono (fun _ he' _ => he'))
    (hcoarse.mono (fun _ hb' _ => hb')) hscale δ hδ
  exact h.mono (fun _ hh => hh ())

/-! ## Avoiding a single exceptional drop -/

/-- The value at the cut itself is unrestricted. A constant function
also satisfies this hypothesis at every cut. -/
def SingleCut (f : ℝ → ℝ) (d : ℝ) : Prop :=
  (∀ x y, x < d → y < d → f x = f y) ∧
  (∀ x y, d < x → d < y → f x = f y)

/-- Constancy includes both endpoints. -/
def Flat (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, f x = f y

variable {f g : ℝ → ℝ} {a₁ b₁ a₂ b₂ a₃ b₃ d d' : ℝ}

/-- A monotone test with two possible output values has a single cut.
For the exceptional factor the test is divisibility by the conductor.
The cases of a test that always or never holds are included. -/
theorem monotone_test_cut (p : ℝ → Prop) (hm : ∀ x y, x ≤ y → p x → p y)
    {u v : ℝ} (hu : ∀ x, p x → f x = u) (hv : ∀ x, ¬ p x → f x = v) :
    ∃ d : ℝ, SingleCut f d := by
  by_cases ha : ∀ x, p x
  · have hh (x y : ℝ) : f x = f y := (hu x (ha x)).trans (hu y (ha y)).symm
    exact ⟨0,fun x y _ _ => hh x y,fun x y _ _ => hh x y⟩
  obtain ⟨t,ht⟩ := not_forall.mp ha
  by_cases hn : ∃ x, p x
  · let S : Set ℝ := {x | p x}
    have hs : S.Nonempty := hn
    have hb : BddBelow S := ⟨t,fun x hx => le_of_not_gt (fun h => ht (hm x t h.le hx))⟩
    have h₁ (x : ℝ) (h : x < sInf S) : f x = v :=
      hv x (fun hx => not_lt_of_ge (csInf_le hb hx) h)
    have h₂ (x : ℝ) (h : sInf S < x) : f x = u := by
      obtain ⟨z,hz,hzx⟩ := exists_lt_of_csInf_lt hs h
      exact hu x (hm z x hzx.le hz)
    exact ⟨sInf S,fun x y hx hy => (h₁ x hx).trans (h₁ y hy).symm,
      fun x y hx hy => (h₂ x hx).trans (h₂ y hy).symm⟩
  have hh (x y : ℝ) : f x = f y :=
    (hv x (fun h => hn ⟨x,h⟩)).trans (hv y (fun h => hn ⟨y,h⟩)).symm
  exact ⟨0,fun x y _ _ => hh x y,fun x y _ _ => hh x y⟩

/-- Any two strictly separated closed intervals cannot both have
a varying value. The two functions can even differ if their cut
position is common. -/
theorem one_flat_of_two (hf : SingleCut f d) (hg : SingleCut g d)
    (hgap : b₁ < a₂) : Flat f a₁ b₁ ∨ Flat g a₂ b₂ := by
  rcases lt_or_ge b₁ d with h|h
  · exact Or.inl fun x hx y hy => hf.1 x y (hx.2.trans_lt h) (hy.2.trans_lt h)
  have h' := h.trans_lt hgap
  exact Or.inr fun x hx y hy => hg.2 x y (h'.trans_le hx.1) (h'.trans_le hy.1)

/-- Among any family of pairwise separated closed intervals, the bad
indices for one test form a subsingleton. -/
theorem at_most_one_bad {ι : Type*} {a b : ι → ℝ} (hf : SingleCut f d)
    (hgap : ∀ i j, i ≠ j → b i < a j ∨ b j < a i) :
    {i | ¬ Flat f (a i) (b i)}.Subsingleton := by
  intro i hi j hj
  by_contra hn
  rcases hgap i j hn with h|h
  · exact (one_flat_of_two hf hf h).elim hi hj
  exact (one_flat_of_two hf hf h).elim hj hi

/-- With L = log P and ε below the indicated bound, the upper
endpoint for the larger cutoff constant is strictly below the
lower endpoint for the smaller cutoff constant. -/
theorem cutoff_gap {c₁ c₂ L : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂)
    (hL : 0 < L) (he : ε < 1-c₁/c₂) :
    L/(6*c₂) < (1-ε)*L/(6*c₁) := by
  have hc : c₁ < (1-ε)*c₂ := (div_lt_iff₀ h₂).mp (by linarith only [he])
  apply (div_lt_div_iff₀ (by positivity : 0 < 6*c₂) (by positivity : 0 < 6*c₁)).mpr
  linarith only [mul_lt_mul_of_pos_right hc hL]

/-- The choice of a constant exceptional factor is pointwise in L.
No fixed branch is required to work for every L. -/
theorem two_cutoffs {c₁ c₂ L : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂)
    (hL : 0 < L) (he : ε < 1-c₁/c₂)
    (hf : SingleCut f d) (hg : SingleCut g d) :
    Flat f ((1-ε)*L/(6*c₁)) (L/(6*c₁)) ∨
      Flat g ((1-ε)*L/(6*c₂)) (L/(6*c₂)) :=
  (one_flat_of_two hg hf (cutoff_gap h₁ h₂ hL he)).symm

/-- If three intervals are strictly separated, a common good
interval exists for two functions, even at unrelated cuts. -/
theorem common_flat_of_three (hf : SingleCut f d) (hg : SingleCut g d')
    (h₁₂ : b₁ < a₂) (h₂ : a₂ ≤ b₂) (h₂₃ : b₂ < a₃) :
    (Flat f a₁ b₁ ∧ Flat g a₁ b₁) ∨
    (Flat f a₂ b₂ ∧ Flat g a₂ b₂) ∨
    (Flat f a₃ b₃ ∧ Flat g a₃ b₃) := by
  have h₁₃ := (h₁₂.trans_le h₂).trans h₂₃
  have hf₁₂ : Flat f a₁ b₁ ∨ Flat f a₂ b₂ := one_flat_of_two hf hf h₁₂
  have hf₁₃ : Flat f a₁ b₁ ∨ Flat f a₃ b₃ := one_flat_of_two hf hf h₁₃
  have hf₂₃ : Flat f a₂ b₂ ∨ Flat f a₃ b₃ := one_flat_of_two hf hf h₂₃
  have hg₁₂ : Flat g a₁ b₁ ∨ Flat g a₂ b₂ := one_flat_of_two hg hg h₁₂
  have hg₁₃ : Flat g a₁ b₁ ∨ Flat g a₃ b₃ := one_flat_of_two hg hg h₁₃
  have hg₂₃ : Flat g a₂ b₂ ∨ Flat g a₃ b₃ := one_flat_of_two hg hg h₂₃
  rcases hf₁₂ with h₁|h₂
  · rcases hf₂₃ with h₂|h₃
    · exact hg₁₂.elim (fun h => .inl ⟨h₁,h⟩) (fun h => .inr (.inl ⟨h₂,h⟩))
    exact hg₁₃.elim (fun h => .inl ⟨h₁,h⟩) (fun h => .inr (.inr ⟨h₃,h⟩))
  rcases hf₁₃ with h₁|h₃
  · exact hg₁₂.elim (fun h => .inl ⟨h₁,h⟩) (fun h => .inr (.inl ⟨h₂,h⟩))
  exact hg₂₃.elim (fun h => .inr (.inl ⟨h₂,h⟩)) (fun h => .inr (.inr ⟨h₃,h⟩))

end
end GrossCrossings.Directional.MovingTransfer
