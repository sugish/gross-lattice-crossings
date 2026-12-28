import GrossCrossings.Directional.SignedArc

/-! One-sided estimates for an injectively labelled rational frequency set. -/

namespace GrossCrossings.Directional.SignedGap
open Finset
open scoped ComplexConjugate
noncomputable section

variable {d : ℕ} [NeZero d] {ι : Type*}
variable (L : Finset ι) (x : ι → ZMod d) (a : ι → ℂ) (D : ι → ℕ) (M : ℕ)

/-- An ordered sum. A pair of distinct labels from the same minor is excluded. -/
def different : ℝ :=
  ∑ i ∈ L, ∑ j ∈ L,
    if D i ≠ D j ∧ dist (x i) (x j) < M then
      ((M - dist (x i) (x j) : ℕ) : ℝ) * (a i * conj (a j)).re
    else 0

omit [NeZero d] in
theorem equal_eq (hx : Set.InjOn x (L : Set ι)) (hm : M ≤ d) :
    equal L x a (arc d M) = (M:ℝ) * ∑ i ∈ L, ‖a i‖ ^ 2 := by
  classical
  rw [equal, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem i hi]
  · rw [if_pos rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [arc, arc_card hm]
  · intro j hj hji
    exact if_neg (fun h => hji (hx hj hi h.symm))

theorem cross_eq (hx : Set.InjOn x (L : Set ι))
    (hm : 2*M ≤ d)
    (hs : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → D i = D j → M ≤ dist (x i) (x j)) :
    cross L x a (arc d M) = different L x a D M := by
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [triangular x hm]
  by_cases hij : x i = x j
  · simp [hx hi hj hij]
  rw [if_neg hij]
  by_cases hdist : dist (x i) (x j) < M
  · have hne : D i ≠ D j := fun he =>
      (hs i hi j hj (fun h => hij (congrArg x h)) he).not_gt hdist
    rw [if_pos ⟨hne,hdist⟩]
  simp [hdist, Nat.sub_eq_zero_of_le (not_lt.mp hdist)]

theorem different_lower (hx : Set.InjOn x (L : Set ι))
    (hm : 2*M ≤ d)
    (hs : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → D i = D j → M ≤ dist (x i) (x j)) :
    -((M:ℝ) * ∑ i ∈ L, ‖a i‖ ^ 2) ≤ different L x a D M := by
  rw [neg_le_iff_add_nonneg, ← equal_eq L x a M hx (by omega), ← cross_eq L x a D M hx hm hs]
  have e := energy L x a (arc d M)
  linarith [show 0 ≤ ∑ t, ‖signal L x a (arc d M) t‖ ^ 2 from
    sum_nonneg fun _ _ => sq_nonneg _]

/-- The input about different minors is an upper bound on the signed sum. -/
theorem distinct_bound (hx : Set.InjOn x (L : Set ι))
    (hm : 2*M ≤ d)
    (hs : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → D i = D j → M ≤ dist (x i) (x j))
    (I : Finset (ZMod d))
    (hi : ∀ k ∈ I, ∃ r : ℤ, (r : ZMod d) = k ∧ 8 * |r| * (M:ℤ) ≤ (d:ℤ))
    {E C : ℝ} (he : (M:ℝ) * ∑ i ∈ L, ‖a i‖ ^ 2 ≤ E)
    (hc : different L x a D M ≤ C) :
    ((M:ℝ)/2)^2 * (∑ k ∈ I, ‖phase L x a k‖ ^ 2) ≤ (d:ℝ) * (E + C) := by
  have h := signed_bound L x a (arc d M) I (r := (M:ℝ)/2) (by positivity) (by
    intro k hk
    obtain ⟨r,rfl,hr⟩ := hi k hk
    exact arc_lower (by omega) r hr)
  rw [equal_eq L x a M hx (by omega), cross_eq L x a D M hx hm hs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add he hc) (by positivity))

end
end GrossCrossings.Directional.SignedGap
