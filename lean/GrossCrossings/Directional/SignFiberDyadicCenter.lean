import GrossCrossings.Directional.SignFiberDyadicTilt

/-!
# Recentring the Bernoulli tilt at a prescribed count

The mean increases continuously from zero to the number of indices. A
finite upper endpoint suffices for existence. For varying lists, bracketing
at each fixed relative perturbation implies convergence of the weight ratio.
No rate or uniformity in the perturbation is required.
-/

namespace GrossCrossings.Directional.SignFiberDyadicCenter

open Finset Filter Topology SignFiberTilt
open scoped Classical
noncomputable section

variable {ι : Type*} {I : Finset ι} {N : ι → ℝ} {k w v t : ℝ}

def A (I : Finset ι) (N : ι → ℝ) (w : ℝ) : ℝ :=
  ∑ i ∈ I, prob N w i

theorem A_zero (I : Finset ι) (N : ι → ℝ) : A I N 0 = 0 := by
  simp [A, prob]

theorem continuous_A (hN : ∀ i ∈ I, 0 < N i) :
    ContinuousOn (A I N) (Set.Ici 0) := by
  apply continuousOn_finsetSum (f := fun i x => prob N x i) I
  intro i hi
  apply continuousOn_id.div (continuousOn_const.add continuousOn_id)
  intro x hx
  exact (add_pos_of_pos_of_nonneg (hN i hi) hx).ne'

theorem strictMono_A (hN : ∀ i ∈ I, 0 < N i) (hI : I.Nonempty) :
    StrictMonoOn (A I N) (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  refine sum_lt_sum_of_nonempty hI fun i hi => ?_
  have hn := hN i hi
  rw [prob, prob, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right hxy hn]

/-- The finite upper endpoint is the sum of the entries divided by the
remaining number of failures. -/
theorem upper_endpoint (hN : ∀ i ∈ I, 0 < N i) (hk : 0 < k) (hk' : k < I.card) :
    let u := (∑ i ∈ I, N i) / ((I.card : ℝ) - k)
    0 < u ∧ k ≤ A I N u := by
  intro u
  have hI := card_pos.mp (Nat.cast_pos.mp (hk.trans hk'))
  have hsum := sum_pos hN hI
  have hd := sub_pos.mpr hk'
  have hu : 0 < u := div_pos hsum hd
  refine ⟨hu, ?_⟩
  calc
    k = ∑ i ∈ I, (1 - N i / u) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_div]
      have e : (∑ i ∈ I, N i) / u = I.card - k := by
        unfold u
        field_simp
      rw [e, sub_sub_cancel]
    _ ≤ A I N u := by
      refine sum_le_sum fun i hi => ?_
      have hn := hN i hi
      unfold prob
      field_simp
      nlinarith [sq_nonneg (N i)]

/-- The requested count may be real. Neither an endpoint count nor an
empty list is admitted. -/
theorem existsUnique_weight (hN : ∀ i ∈ I, 0 < N i) (hk : 0 < k) (hk' : k < I.card) :
    ∃! v : ℝ, 0 < v ∧ A I N v = k := by
  have hI := card_pos.mp (Nat.cast_pos.mp (hk.trans hk'))
  obtain ⟨hu,hup⟩ := upper_endpoint hN hk hk'
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc hu.le
    ((continuous_A hN).mono Set.Icc_subset_Ici_self)
    (show k ∈ Set.Icc (A I N 0) _ from ⟨by rw [A_zero]; exact hk.le, hup⟩)
  have hm := strictMono_A hN hI
  have hv' : 0 < v := (hm.lt_iff_lt (Set.mem_Ici.mpr le_rfl) hv.1).mp
    (by rw [A_zero, he]; exact hk)
  refine ⟨v, ⟨hv',he⟩, ?_⟩
  intro x hx
  exact hm.injOn hx.1.le hv.1 (hx.2.trans he.symm)

/-- A total choice for moving rows. The default value has no role in the limit. -/
def center (I : Finset ι) (N : ι → ℝ) (k : ℝ) : ℝ :=
  if h : (∀ i ∈ I, 0 < N i) ∧ 0 < k ∧ k < I.card then
    (existsUnique_weight h.1 h.2.1 h.2.2).choose
  else 1

theorem center_spec (hN : ∀ i ∈ I, 0 < N i) (hk : 0 < k) (hk' : k < I.card) :
    0 < center I N k ∧ A I N (center I N k) = k := by
  rw [center, dif_pos ⟨hN,hk,hk'⟩]
  exact (existsUnique_weight hN hk hk').choose_spec.1

theorem bracket (hN : ∀ i ∈ I, 0 < N i) (hI : I.Nonempty)
    (hw : 0 < w) (hv : 0 < v) (he : A I N v = k)
    (ht : 0 < t) (ht' : t < 1)
    (hl : A I N (w * (1 - t)) ≤ k) (hu : k ≤ A I N (w * (1 + t))) :
    |v / w - 1| ≤ t := by
  have hm := strictMono_A hN hI
  have hp : 0 ≤ w * (1 - t) := mul_nonneg hw.le (sub_nonneg.mpr ht'.le)
  have hn : 0 ≤ w * (1 + t) := by positivity
  rw [← he] at hl hu
  have h₁ := (le_div_iff₀' hw).mpr ((hm.le_iff_le hp hv.le).mp hl)
  have h₂ := (div_le_iff₀' hw).mpr ((hm.le_iff_le hv.le hn).mp hu)
  rw [abs_le]
  constructor <;> linarith

section Moving

variable {α : Type*} {L : Filter α} {J : α → Type*}
  {S : ∀ i, Finset (J i)} {p : ∀ i, J i → ℝ} {K W V : α → ℝ}

/-- A bound for each fixed t suffices, with a starting index allowed to depend on t. -/
def Brackets (L : Filter α) (S : ∀ i, Finset (J i)) (p : ∀ i, J i → ℝ)
    (K W : α → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → ∀ᶠ i in L,
    A (S i) (p i) (W i * (1 - t)) ≤ K i ∧ K i ≤ A (S i) (p i) (W i * (1 + t))

theorem moving_ratio (h : ∀ᶠ i in L, (∀ j ∈ S i, 0 < p i j) ∧ (S i).Nonempty ∧
    0 < W i ∧ 0 < V i ∧ A (S i) (p i) (V i) = K i)
    (hb : Brackets L S p K W) :
    Tendsto (fun i => V i / W i) L (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t := min (ε / 2) (1 / 2)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hε' : t < ε := (min_le_left _ _).trans_lt (by linarith)
  filter_upwards [h, hb t ht ht'] with i hi hi'
  obtain ⟨hp,hI,hw,hv,he⟩ := hi
  rw [Real.dist_eq]
  exact (bracket hp hI hw hv he ht ht' hi'.1 hi'.2).trans_lt hε'

/-- The canonically recentered weight is asymptotic to the reference weight. -/
theorem center_ratio (h : ∀ᶠ i in L, (∀ j ∈ S i, 0 < p i j) ∧
    0 < W i ∧ 0 < K i ∧ K i < (S i).card)
    (hb : Brackets L S p K W) :
    Tendsto (fun i => center (S i) (p i) (K i) / W i) L (𝓝 1) := by
  apply moving_ratio _ hb
  filter_upwards [h] with i hi
  obtain ⟨hp,hw,hk,hk'⟩ := hi
  exact ⟨hp, card_pos.mp (Nat.cast_pos.mp (hk.trans hk')), hw, center_spec hp hk hk'⟩

end Moving
end
end GrossCrossings.Directional.SignFiberDyadicCenter
