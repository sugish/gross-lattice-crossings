import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Finset ComplexConjugate

/-!
# Propagating cancellation through a bounded number of differences

The finite Cauchy–Schwarz estimate uses ordered pairs of shifts, so the
diagonal can be grouped with small differences. The resulting induction
proves a power saving at every finite depth. The terminal oscillatory
sum bound is an input. The final section controls the
small exceptional frequency set from a fourth-moment bound.
-/

namespace GrossCrossings.Directional.ShiftSaving
noncomputable section

private theorem norm_sum_sq (S : Finset ℤ) (a : ℤ → ℂ) :
    ‖∑ n ∈ S, a n‖ ^ 2 ≤ (S.card : ℝ) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  calc
    _ ≤ (∑ n ∈ S, ‖a n‖)^2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ _ := by
      simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun n => ‖a n‖)

private theorem expand_sq (H : Finset ℕ) (b : ℕ → ℂ) :
    ‖∑ h ∈ H, b h‖ ^ 2 = ∑ p ∈ H ×ˢ H, (b p.1 * conj (b p.2)).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj, map_sum, sum_mul_sum, Complex.re_sum, sum_product]
  simp [Complex.re_sum]

/-- Periodic factors that have not been removed remain periodic after
each correlation, even when its two shifts are unrelated to the period. -/
theorem period_preserved {d : ℤ} {a : ℤ → ℂ} (ha : ∀ n, a (n+d) = a n)
    (u v n : ℤ) :
    a (n+d+u) * conj (a (n+d+v)) = a (n+u) * conj (a (n+v)) := by
  rw [add_right_comm n d u, add_right_comm n d v, ha, ha]

/-- If W supports b and S contains each translated support, this is the
common-sum hypothesis in `shift_cs` for shifts by multiples of d. -/
theorem periodic_sum {d : ℤ} {a b : ℤ → ℂ} {S W : Finset ℤ}
    (ha : ∀ n, a (n+d) = a n) (hb : ∀ n ∉ W, b n = 0)
    (h : ℕ) (hs : ∀ n ∈ W, n-(h:ℤ)*d ∈ S) :
    ∑ n ∈ S, a n * b (n+(h:ℤ)*d) = ∑ n ∈ W, a n * b n := by
  have hm : ∀ k : ℕ, ∀ n : ℤ, a (n+(k:ℤ)*d) = a n := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,ha,ih]
  have hs' : W ⊆ S.image (fun n => n+(h:ℤ)*d) := by
    intro n hn
    exact mem_image.mpr ⟨_,hs n hn,sub_add_cancel _ _⟩
  have he : ∑ n ∈ W, a n * b n =
      ∑ n ∈ S.image (fun n => n+(h:ℤ)*d), a n * b n := by
    refine sum_subset hs' (fun n _ hn => ?_)
    rw [hb n hn,mul_zero]
  have hin : Set.InjOn (fun n : ℤ => n+(h:ℤ)*d) S :=
    fun _ _ _ _ he' => add_right_cancel he'
  rw [he, sum_image hin]
  exact sum_congr rfl (fun n _ => by rw [hm])

/-- The common sum is unchanged by each shift. For applications take
`b n h = b₁ (n + h*d)` and let S contain the union of their supports.
Its cardinality is bounded by `K*N`. Correlations may be majorized
by their absolute values. Both orientations are kept in the sum. -/
theorem shift_cs (S : Finset ℤ) (H : Finset ℕ) (a : ℤ → ℂ)
    (b : ℤ → ℕ → ℂ) (z : ℂ) (N K : ℝ) (y : ℕ × ℕ → ℝ)
    (hN : 0 < N) (hK : 0 ≤ K) (hS : (S.card : ℝ) ≤ K*N)
    (ha : ∀ n ∈ S, ‖a n‖ ≤ 1)
    (hz : ∀ h ∈ H, ∑ n ∈ S, a n * b n h = z)
    (hy : ∀ p ∈ H ×ˢ H, (∑ n ∈ S, b n p.1 * conj (b n p.2)).re ≤ N * y p) :
    ((H ×ˢ H).card : ℝ) * (‖z‖/N)^2 ≤ K * ∑ p ∈ H ×ˢ H, y p := by
  have hsum : ∑ n ∈ S, a n * ∑ h ∈ H, b n h = (H.card : ℂ) * z := by
    simp_rw [mul_sum]
    rw [sum_comm, sum_congr rfl hz, sum_const, nsmul_eq_mul]
  have hh := norm_sum_sq S (fun n => a n * ∑ h ∈ H, b n h)
  rw [hsum, norm_mul, Complex.norm_natCast, mul_pow] at hh
  have he : ∑ n ∈ S, ‖∑ h ∈ H, b n h‖ ^ 2 ≤ N * ∑ p ∈ H ×ˢ H, y p := by
    simp_rw [expand_sq]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun p hp => ?_
    simpa only [Complex.re_sum] using hy p hp
  rw [card_product,Nat.cast_mul,← sq,div_pow,← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0 < N^2)).mpr
  calc
    _ ≤ _ := hh
    _ ≤ K*N * ∑ n ∈ S, ‖∑ h ∈ H, b n h‖ ^ 2 := by
      refine mul_le_mul hS (sum_le_sum fun n hn => ?_) (by positivity) (by positivity)
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha n hn)
    _ ≤ K*N * (N * ∑ p ∈ H ×ˢ H, y p) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

/-- A row of ordered pairs contains at most 2m+1 differences of
absolute value at most m. The count includes equal shifts. -/
def near (H : Finset ℕ) (m : ℕ) : Finset (ℕ × ℕ) :=
  (H ×ˢ H).filter (fun p => p.1 ≤ p.2+m ∧ p.2 ≤ p.1+m)

theorem near_card (H : Finset ℕ) (m : ℕ) :
    (near H m).card ≤ H.card * (2*m+1) := by
  have hi : (near H m).card ≤ (H ×ˢ range (2*m+1)).card := by
    refine card_le_card_of_injOn (fun p => (p.1,p.2+m-p.1)) ?_ ?_
    · intro p hp
      obtain ⟨hm,hl,hu⟩ := mem_filter.mp hp
      exact mem_product.mpr ⟨(mem_product.mp hm).1,mem_range.mpr (show p.2+m-p.1 < 2*m+1 by omega)⟩
    intro p hp p' hp' he
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hp
    obtain ⟨_,hl',hu'⟩ := mem_filter.mp hp'
    simp only [Prod.mk.injEq] at he
    exact Prod.ext he.1 (by omega)
  simpa only [card_product,card_range] using hi

theorem near_rate {H : Finset ℕ} {m : ℕ} {δ : ℝ}
    (h₁ : 1 ≤ δ*H.card) (hm : (m:ℝ) ≤ δ*H.card) :
    ((near H m).card : ℝ) ≤ (3*δ)*(H ×ˢ H).card := by
  have hc : ((near H m).card : ℝ) ≤ H.card * (2*(m:ℝ)+1) := by
    exact_mod_cast near_card H m
  rw [card_product,Nat.cast_mul]
  apply hc.trans
  calc
    _ ≤ (H.card : ℝ) * (3*δ*H.card) :=
      mul_le_mul_of_nonneg_left (by linarith only [h₁,hm]) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- A node lists the normalized child correlations. The exception set
contains short differences, including the diagonal. Its relative size
is at most q. The child sets and step lengths can vary at each node. -/
def Tree (q K : ℝ) : ℕ → ℝ → Prop
  | 0, x => x ≤ K*q
  | s+1, x => ∃ (F E : Finset (ℕ × ℕ)) (y : ℕ × ℕ → ℝ),
      F.Nonempty ∧ E ⊆ F ∧ (E.card : ℝ) ≤ q * F.card ∧
      (F.card : ℝ) * x^2 ≤ K * ∑ p ∈ F, y p ∧
      (∀ p ∈ E, y p ≤ K) ∧ (∀ p ∈ F \ E, Tree q K s (y p))

/-- Instantiate a recursive step directly from the common shifted sum,
without assuming the squared sum estimate. -/
theorem shift_step {q K N : ℝ} {s : ℕ} (S : Finset ℤ) (H : Finset ℕ)
    (a : ℤ → ℂ) (b : ℤ → ℕ → ℂ) (z : ℂ) (y : ℕ × ℕ → ℝ)
    (E : Finset (ℕ × ℕ)) (hN : 0 < N) (hK : 0 ≤ K) (hH : H.Nonempty)
    (hS : (S.card : ℝ) ≤ K*N) (ha : ∀ n ∈ S, ‖a n‖ ≤ 1)
    (hz : ∀ h ∈ H, ∑ n ∈ S, a n * b n h = z)
    (hy : ∀ p ∈ H ×ˢ H, (∑ n ∈ S, b n p.1 * conj (b n p.2)).re ≤ N * y p)
    (hE : E ⊆ H ×ˢ H) (he : (E.card : ℝ) ≤ q * (H ×ˢ H).card)
    (hbad : ∀ p ∈ E, y p ≤ K) (hgood : ∀ p ∈ (H ×ˢ H) \ E, Tree q K s (y p)) :
    Tree q K (s+1) (‖z‖/N) :=
  ⟨_, E, y, hH.product hH, hE, he, shift_cs S H a b z N K y hN hK hS ha hz hy,
   hbad, hgood⟩

private theorem child_sum {q K δ : ℝ} {F E : Finset (ℕ × ℕ)} {y : ℕ × ℕ → ℝ}
    (hk : 0 ≤ K) (hδ : 0 ≤ δ) (hq : q ≤ δ) (hEF : E ⊆ F)
    (he : (E.card : ℝ) ≤ q * F.card) (hb : ∀ p ∈ E, y p ≤ K)
    (hg : ∀ p ∈ F \ E, y p ≤ 2*K*δ) :
    ∑ p ∈ F, y p ≤ (F.card : ℝ) * (3*K*δ) := by
  have heb : ∑ p ∈ E, y p ≤ (δ * F.card) * K := by
    have he' := he.trans (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _))
    have hi := sum_le_card_nsmul E y K hb
    rw [nsmul_eq_mul] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right he' hk)
  have hfg : ∑ p ∈ F \ E, y p ≤ (F.card : ℝ) * (2*K*δ) := by
    have hi := sum_le_card_nsmul (F \ E) y _ hg
    rw [nsmul_eq_mul] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity))
  rw [← sum_sdiff hEF]
  linarith only [heb,hfg]

/-- A uniform constant and a quantitative loss of one square root at
each step. No independence or agreement among different subtrees is used. -/
theorem depth_bound {q K x : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hk : 0 ≤ K)
    {s : ℕ} (h : Tree q K s x) : x ≤ 2*K*q^((1:ℝ)/2^s) := by
  induction s generalizing x with
  | zero =>
    change x ≤ K*q at h
    rw [pow_zero, div_one, Real.rpow_one]
    linarith only [h,mul_nonneg hk hq.le]
  | succ s ih =>
    obtain ⟨F,E,y,hF,hEF,he,hcs,hb,hg⟩ := h
    let δ := q^((1:ℝ)/2^s)
    have hδ : 0 ≤ δ := by unfold δ; positivity
    have hqδ : q ≤ δ := by
      have h₁ : 1 ≤ (2:ℝ)^s := one_le_pow₀ (by norm_num)
      have hh : (1:ℝ)/2^s ≤ 1 := by
        apply (div_le_iff₀ (by positivity : (0:ℝ)<2^s)).mpr
        simpa using h₁
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hq hq' hh
    have hs := child_sum hk hδ hqδ hEF he hb (fun p hp => ih (hg p hp))
    have hf : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
    have hh : x^2 ≤ 3*K^2*δ := by
      apply le_of_mul_le_mul_left _ hf
      exact (hcs.trans (mul_le_mul_of_nonneg_left hs hk)).trans_eq (by ring)
    have heq : (q^((1:ℝ)/2^(s+1)))^2 = δ := by
      rw [← Real.rpow_mul_natCast hq.le]
      unfold δ
      congr 1
      rw [pow_succ]
      push_cast
      field_simp
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, heq]
    linarith only [hh,mul_nonneg (sq_nonneg K) hδ]

/-- In particular if both the terminal bound and the discarded fraction
save v in base Q, then the initial sum saves v / 2^s in base Q. -/
theorem power_saving {Q v K x : ℝ} (hQ : 1 ≤ Q) (hv : 0 < v) (hk : 0 ≤ K)
    {s : ℕ} (h : Tree (Q^(-v)) K s x) :
    x ≤ 2*K*Q^(-(v/2^s)) := by
  have hQ' : 0 < Q := by linarith only [hQ]
  have hq : Q^(-v) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hQ (by linarith)
  have hh := depth_bound (by positivity) hq hk h
  rw [← Real.rpow_mul hQ'.le, show -v * ((1:ℝ)/2^s) = -(v/2^s) by ring] at hh
  exact hh

/-! ## The exceptional set of frequencies -/

open MeasureTheory

/-- Low frequencies or large values of the center sum. -/
def exceptional (M : ℝ → ℂ) (T U L : ℝ) : Set ℝ :=
  {t | t ∈ Set.Icc (-T) T ∧ (|t| ≤ U ∨ L < ‖M t‖)}

theorem on_complement {M : ℝ → ℂ} {T U L t : ℝ}
    (ht : t ∈ Set.Icc (-T) T \ exceptional M T U L) :
    U < |t| ∧ ‖M t‖ ≤ L := by
  exact ⟨lt_of_not_ge (fun h => ht.2 ⟨ht.1, Or.inl h⟩),
    le_of_not_gt (fun h => ht.2 ⟨ht.1, Or.inr h⟩)⟩

theorem measurable_exceptional {M : ℝ → ℂ} (hc : Continuous M) (T U L : ℝ) :
    MeasurableSet (exceptional M T U L) :=
  measurableSet_Icc.inter ((measurableSet_le continuous_id.abs.measurable
    measurable_const).union (measurableSet_lt measurable_const hc.norm.measurable))

/-- Continuous fourth moment controls the full exceptional set. -/
theorem small_set {M : ℝ → ℂ} (hc : Continuous M) (T : ℝ)
    {U L : ℝ} (hu : 0 ≤ U) (hl : 0 < L) :
    volume.real (exceptional M T U L) ≤
      2*U + (∫ t in Set.Icc (-T) T, ‖M t‖^4) / L^4 := by
  let A : Set ℝ := Set.Icc (-T) T ∩ {t | L < ‖M t‖}
  have ha : MeasurableSet A :=
    measurableSet_Icc.inter (measurableSet_lt measurable_const hc.norm.measurable)
  have has : A ⊆ Set.Icc (-T) T := Set.inter_subset_left
  have hf : volume A < ⊤ := (measure_mono has).trans_lt measure_Icc_lt_top
  have hi : IntegrableOn (fun t => ‖M t‖^4) (Set.Icc (-T) T) volume :=
    (hc.norm.pow 4).integrableOn_Icc
  have he : volume.real A * L^4 ≤ ∫ t in A, ‖M t‖^4 := by
    apply setIntegral_ge_of_const_le ha hf.ne _ (hi.mono_set has)
    exact fun t ht => pow_le_pow_left₀ hl.le ht.2.le 4
  have he' : volume.real A ≤ (∫ t in Set.Icc (-T) T, ‖M t‖^4) / L^4 := by
    apply (le_div_iff₀ (by positivity : 0 < L^4)).mpr
    exact he.trans (setIntegral_mono_set hi
      (ae_of_all _ fun t => by change 0 ≤ ‖M t‖^4; positivity) (ae_of_all _ fun _ h => has h))
  have hs : exceptional M T U L ⊆ Set.Icc (-U) U ∪ A := by
    rintro t ⟨ht,h|h⟩
    · exact Or.inl (abs_le.mp h)
    exact Or.inr ⟨ht,h⟩
  have hI : volume.real (Set.Icc (-U) U) = 2*U := by
    rw [Real.volume_real_Icc, max_eq_left (by linarith only [hu])]
    ring
  calc
    _ ≤ _ := measureReal_mono hs (measure_union_lt_top measure_Icc_lt_top hf).ne
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add hI.le he'

/-- Writing the loss in the fourth moment as a fixed ε gives the same
loss in the exponent of the exceptional measure. -/
theorem exceptional_scale {M : ℝ → ℂ} {P T R η κ ε : ℝ}
    (hc : Continuous M) (hp : 1 ≤ P) (hr : 0 < R) (hε : 0 ≤ ε)
    (hm : (∫ t in Set.Icc (-T) T, ‖M t‖^4) ≤ R^4 * P^ε) :
    volume.real (exceptional M T (P^η) (R*P^(-κ))) ≤
      3*P^(max η (4*κ)+ε) := by
  have hp' : 0 < P := lt_of_lt_of_le zero_lt_one hp
  apply (small_set hc T (by positivity : 0 ≤ P^η) (by positivity : 0 < R*P^(-κ))).trans
  have hb : (∫ t in Set.Icc (-T) T, ‖M t‖^4) / (R*P^(-κ))^4 ≤ P^(4*κ+ε) := by
    apply (div_le_iff₀ (by positivity : 0 < (R*P^(-κ))^4)).mpr
    apply hm.trans_eq
    rw [mul_pow, mul_left_comm, ← Real.rpow_mul_natCast hp'.le, ← Real.rpow_add hp']
    push_cast
    ring_nf
  have h₁ : P^η ≤ P^(max η (4*κ)+ε) :=
    Real.rpow_le_rpow_of_exponent_le hp
      ((le_max_left _ _).trans (le_add_of_nonneg_right hε))
  have h₂ : P^(4*κ+ε) ≤ P^(max η (4*κ)+ε) :=
    Real.rpow_le_rpow_of_exponent_le hp (add_le_add_left (le_max_right _ _) _)
  linarith only [hb,h₁,h₂]

/-- Absorb the volume of the exceptional set. Apply with c equal to
the zero-strip width or to the twisted-sum saving. Both the moment
and pointwise estimates may lose ε in the exponent. -/
theorem exceptional_error {M f : ℝ → ℂ} {P T R η κ ε c B : ℝ}
    (hc : Continuous M) (hfm : Measurable f) (hp : 1 ≤ P) (hr : 0 < R) (hε : 0 ≤ ε) (hb : 0 ≤ B)
    (hgap : max η (4*κ) < c) (he : 4*ε ≤ c - max η (4*κ))
    (hm : (∫ t in Set.Icc (-T) T, ‖M t‖^4) ≤ R^4 * P^ε)
    (hf : ∀ t ∈ exceptional M T (P^η) (R*P^(-κ)), ‖f t‖ ≤ B*P^(-c+ε)) :
    IntegrableOn f (exceptional M T (P^η) (R*P^(-κ))) volume ∧
    (∫ t in exceptional M T (P^η) (R*P^(-κ)), ‖f t‖) ≤
      3*B*P^(-(c-max η (4*κ))/2) ∧ 0 < (c-max η (4*κ))/2 := by
  let E := exceptional M T (P^η) (R*P^(-κ))
  have hp' : 0 < P := lt_of_lt_of_le zero_lt_one hp
  have hs : E ⊆ Set.Icc (-T) T := fun _ ht => ht.1
  have he' : volume E < ⊤ := (measure_mono hs).trans_lt measure_Icc_lt_top
  refine ⟨?_, ?_, by linarith only [hgap]⟩
  · refine (integrableOn_const (C := B*P^(-c+ε)) he'.ne).mono' hfm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurable_exceptional hc T (P^η) (R*P^(-κ)))] with t ht
    exact hf t ht
  have he'' : ∀ t ∈ E, ‖‖f t‖‖ ≤ B*P^(-c+ε) := by
    intro t ht
    simpa only [norm_norm] using hf t ht
  have hvol := exceptional_scale (η := η) (κ := κ) hc hp hr hε hm
  calc
    _ ≤ ‖∫ t in E, ‖f t‖‖ := le_abs_self _
    _ ≤ _ := norm_setIntegral_le_of_norm_le_const he' he''
    _ ≤ B*P^(-c+ε) * (3*P^(max η (4*κ)+ε)) :=
      mul_le_mul_of_nonneg_left hvol (by positivity)
    _ = 3*B*P^((-c+ε)+(max η (4*κ)+ε)) := by rw [Real.rpow_add hp' (-c+ε)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp (by linarith only [he])) (by positivity)

/-- The complementary error estimated in terms of R is small compared
with K after allowing a power loss of at most κ/4. -/
theorem complementary_scale {P R K ε κ : ℝ} (hp : 1 ≤ P) (hk : 0 ≤ K)
    (he : ε ≤ κ/4) (hc : R*P^(-κ/2) ≤ K) :
    R * P^(-κ+ε) ≤ K * P^(-κ/4) := by
  have hp' : 0 < P := lt_of_lt_of_le zero_lt_one hp
  calc
    _ = R*P^(-κ/2)*P^(-κ/2+ε) := by
      rw [mul_assoc, ← Real.rpow_add hp', show -κ/2+(-κ/2+ε) = -κ+ε by ring]
    _ ≤ K * P^(-κ/2+ε) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp (by linarith only [he])) hk

/-- Uniform bounds for arbitrary unit-ball coefficients are exactly
bounds for the sum of absolute errors at the individual centers. -/
theorem absolute_errors_iff {ι : Type*} (S : Finset ι) (e : ι → ℂ) (B : ℝ) :
    (∀ a : ι → ℂ, (∀ i, ‖a i‖ ≤ 1) → ‖∑ i ∈ S, a i * e i‖ ≤ B) ↔
      ∑ i ∈ S, ‖e i‖ ≤ B := by
  constructor
  · intro h
    let a : ι → ℂ := fun i => (‖e i‖ : ℂ) / e i
    have ha : ∀ i, ‖a i‖ ≤ 1 := by
      intro i
      by_cases he : e i = 0
      · simp [a,he]
      rw [show a i = (‖e i‖ : ℂ) / e i by rfl, norm_div, Complex.norm_real,
        norm_norm, div_self (norm_ne_zero_iff.mpr he)]
    have hh : ∀ i, a i * e i = (‖e i‖ : ℂ) := by
      intro i
      by_cases he : e i = 0
      · simp [a,he]
      exact div_mul_cancel₀ _ he
    have h₁ := h a ha
    simp_rw [hh] at h₁
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h₁
    exact h₁
  intro h a ha
  apply (norm_sum_le _ _).trans
  apply le_trans _ h
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (ha i)

end
end GrossCrossings.Directional.ShiftSaving
