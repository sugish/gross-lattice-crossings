import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite maximal inequality for signed one-jump paths

After the jump times and jump sizes are fixed, average over independent
fair signs. Simultaneous jumps are allowed. The proof reflects all future
signs and sums the increases in the running absolute maximum.
-/

namespace GrossCrossings.Directional.ThreeMaximal

noncomputable section

open scoped Classical

variable {ι α : Type*} [Fintype ι] [LinearOrder α]

/-- Retain the past signs and reverse all others. -/
def reflect (p : ι → Prop) (σ : ι → Bool) : ι → Bool :=
  fun i => if p i then σ i else !(σ i)

omit [Fintype ι] in
theorem reflect_involutive (p : ι → Prop) : Function.Involutive (reflect p) := by
  intro σ
  funext i
  by_cases hi : p i <;> simp [reflect, hi]

theorem reflect_sum (p : ι → Prop) (f : (ι → Bool) → ℝ) :
    ∑ σ, f (reflect p σ) = ∑ σ, f σ :=
  Equiv.sum_comp ((reflect_involutive p).toPerm (reflect p)) f

/-- One increment, with either of its two possible signs. -/
def term (w : ι → ℝ) (σ : ι → Bool) (i : ι) : ℝ :=
  if σ i then w i else -w i

def total (w : ι → ℝ) (σ : ι → Bool) : ℝ := ∑ i, term w σ i

def kept (p : ι → Prop) (w : ι → ℝ) (σ : ι → Bool) : ℝ :=
  ∑ i, if p i then term w σ i else 0

theorem reflect_add (p : ι → Prop) (w : ι → ℝ) (σ : ι → Bool) :
    total w σ + total w (reflect p σ) = 2 * kept p w σ := by
  unfold total kept
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : p i <;> cases hσ : σ i <;> simp [term, reflect, hi, hσ, two_mul]

theorem kept_reflect {p q : ι → Prop} (hpq : ∀ i, p i → q i)
    (w : ι → ℝ) (σ : ι → Bool) :
    kept p w (reflect q σ) = kept p w σ := by
  unfold kept
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : p i
  · simp [hi, term, reflect, hpq i hi]
  · simp [hi]

/-- Orthogonality against all the other increments by reversing them at once. -/
theorem term_total (w : ι → ℝ) (i : ι) :
    (∑ σ, term w σ i * total w σ) = Fintype.card (ι → Bool) * w i ^ 2 := by
  let p : ι → Prop := fun j => j = i
  let f : (ι → Bool) → ℝ := fun σ => term w σ i * total w σ
  have hpair (σ : ι → Bool) : f σ + f (reflect p σ) = 2 * w i ^ 2 := by
    have hterm : term w (reflect p σ) i = term w σ i := by simp [term, reflect, p]
    have hi : kept p w σ = term w σ i := by simp [kept, p]
    dsimp [f]
    rw [hterm, ← mul_add, reflect_add, hi]
    cases hs : σ i <;> simp [term, hs] <;> ring
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun σ _ => hpair σ)
  rw [Finset.sum_add_distrib, reflect_sum p f, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at he
  change (∑ σ, f σ) = _
  linarith

/-- The endpoint second moment under the uniform sign law. -/
theorem total_sq (w : ι → ℝ) :
    (∑ σ, total w σ ^ 2) = Fintype.card (ι → Bool) * ∑ i, w i ^ 2 := by
  calc
    _ = ∑ σ, ∑ i, term w σ i * total w σ := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.sum_mul, sq]
      rfl
    _ = _ := by rw [Finset.sum_comm, Finset.mul_sum]; simp_rw [term_total]

/-- A nonnegative weight invariant under reflection may be pulled through
the comparison of partial and terminal absolute sums. -/
theorem weighted_end (p : ι → Prop) (w : ι → ℝ) (a : (ι → Bool) → ℝ)
    (ha : ∀ σ, 0 ≤ a σ) (hinv : ∀ σ, a (reflect p σ) = a σ) :
    (∑ σ, a σ * (2 * |kept p w σ|)) ≤ 2 * ∑ σ, a σ * |total w σ| := by
  let f : (ι → Bool) → ℝ := fun σ => a σ * |total w σ|
  calc
    _ ≤ ∑ σ, (f σ + f (reflect p σ)) := by
      refine Finset.sum_le_sum fun σ _ => ?_
      dsimp [f]
      rw [hinv, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (ha σ)
      have h := abs_add_le (total w σ) (total w (reflect p σ))
      rwa [reflect_add, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    _ = _ := by rw [Finset.sum_add_distrib, reflect_sum p f, two_mul]

/-- The running absolute maximum over a finite set of observation times. -/
def running (T : Finset α) (P : α → ι → Prop) (w : ι → ℝ) (σ : ι → Bool) : ℝ :=
  if ht : T.Nonempty then T.sup' ht (fun t => |kept (P t) w σ|) else 0

theorem running_insert (T : Finset α) (t : α) (P : α → ι → Prop)
    (w : ι → ℝ) (σ : ι → Bool) :
    running (insert t T) P w σ = max |kept (P t) w σ| (running T P w σ) := by
  unfold running
  rw [dif_pos (Finset.insert_nonempty t T)]
  by_cases ht : T.Nonempty
  · rw [dif_pos ht, Finset.sup'_insert ht]
  · rw [dif_neg ht, max_eq_left (abs_nonneg _)]
    simp [Finset.not_nonempty_iff_eq_empty.mp ht]

omit [LinearOrder α] in
theorem running_reflect (T : Finset α) (P : α → ι → Prop) (q : ι → Prop)
    (hpq : ∀ t ∈ T, ∀ i, P t i → q i)
    (w : ι → ℝ) (σ : ι → Bool) :
    running T P w (reflect q σ) = running T P w σ := by
  unfold running
  split
  next ht =>
    apply le_antisymm
    · apply Finset.sup'_le
      intro t ht'
      rw [kept_reflect (hpq t ht')]
      exact Finset.le_sup' (fun t => |kept (P t) w σ|) ht'
    · apply Finset.sup'_le
      intro t ht'
      rw [← kept_reflect (hpq t ht')]
      exact Finset.le_sup' (fun t => |kept (P t) w (reflect q σ)|) ht'
  · rfl

/-- Summation of the increases in the square of the running maximum.
Each increase in the maximum is unchanged by reversing future signs. -/
theorem running_sq_le (T : Finset α) (P : α → ι → Prop)
    (hP : ∀ s t, s ≤ t → ∀ i, P s i → P t i) (w : ι → ℝ) :
    (∑ σ, running T P w σ ^ 2) ≤ 2 * ∑ σ, running T P w σ * |total w σ| := by
  induction T using Finset.induction_on_max with
  | empty => simp [running]
  | insert t T ht ih =>
    let a := fun σ => running (insert t T) P w σ - running T P w σ
    have ha : ∀ σ, 0 ≤ a σ := by
      intro σ
      unfold a
      rw [running_insert]
      exact sub_nonneg.mpr (le_max_right _ _)
    have hinv : ∀ σ, a (reflect (P t) σ) = a σ := by
      intro σ
      unfold a
      rw [running_insert, running_insert, kept_reflect (fun i h => h : ∀ i, P t i → P t i),
        running_reflect T P (P t) (fun s hs => hP s t (ht s hs).le)]
    have hi : (∑ σ, (running (insert t T) P w σ ^ 2 - running T P w σ ^ 2)) ≤
        2 * ∑ σ, a σ * |total w σ| := by
      refine le_trans ?_ (weighted_end (P t) w a ha hinv)
      refine Finset.sum_le_sum fun σ _ => ?_
      unfold a
      rw [running_insert]
      rcases le_total |kept (P t) w σ| (running T P w σ) with h | h
      · rw [max_eq_right h]
        simp
      · rw [max_eq_left h]
        nlinarith [sq_nonneg (|kept (P t) w σ| - running T P w σ)]
    dsimp only [a] at hi
    simp only [sub_mul, Finset.sum_sub_distrib] at hi
    linarith only [hi, ih]

/-- The unnormalized L² estimate for nested sets of active indices. -/
theorem doob_sum (T : Finset α) (P : α → ι → Prop)
    (hP : ∀ s t, s ≤ t → ∀ i, P s i → P t i) (w : ι → ℝ) :
    (∑ σ, running T P w σ ^ 2) ≤ 4 * (Fintype.card (ι → Bool) * ∑ i, w i ^ 2) := by
  have hi : (∑ σ, 4 * (running T P w σ * |total w σ|)) ≤
      ∑ σ, (running T P w σ ^ 2 + 4 * total w σ ^ 2) := by
    refine Finset.sum_le_sum fun σ _ => ?_
    have h := sq_nonneg (running T P w σ - 2 * |total w σ|)
    nlinarith only [h, sq_abs (total w σ)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, total_sq] at hi
  linarith only [hi, running_sq_le T P hP w]

omit [LinearOrder α] in
theorem abs_le_running {T : Finset α} {t : α} (ht : t ∈ T) (P : α → ι → Prop)
    (w : ι → ℝ) (σ : ι → Bool) :
    |kept (P t) w σ| ≤ running T P w σ := by
  rw [running, dif_pos (show T.Nonempty from ⟨t, ht⟩)]
  exact Finset.le_sup' (fun t => |kept (P t) w σ|) ht

omit [LinearOrder α] in
theorem running_le {T : Finset α} {P : α → ι → Prop} {w : ι → ℝ} {σ : ι → Bool}
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ t ∈ T, |kept (P t) w σ| ≤ B) :
    running T P w σ ≤ B := by
  unfold running
  split
  · exact Finset.sup'_le _ _ h
  · exact hB

omit [LinearOrder α] in
theorem running_nonneg (T : Finset α) (P : α → ι → Prop) (w : ι → ℝ) (σ : ι → Bool) :
    0 ≤ running T P w σ := by
  rcases T.eq_empty_or_nonempty with ht | ⟨t, ht⟩
  · simp [ht, running]
  · exact (abs_nonneg _).trans (abs_le_running ht P w σ)

/-- A monotone mask permits coordinates that never jump. -/
theorem doob_mask (T : Finset α) (P : α → ι → Prop)
    (hP : ∀ s t, s ≤ t → ∀ i, P s i → P t i) (w : ι → ℝ) :
    (∑ σ, running T P w σ ^ 2) / Fintype.card (ι → Bool) ≤ 4 * ∑ i, w i ^ 2 := by
  have hpos : 0 < (Fintype.card (ι → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hpos).mpr
  exact (doob_sum T P hP w).trans (le_of_eq (by ring))

/-- Maximum absolute partial sum over the given times, with deterministic
jump time τ i and signed size ±w i for every index i. -/
def maximal (T : Finset α) (τ : ι → α) (w : ι → ℝ) (σ : ι → Bool) : ℝ :=
  running T (fun t i => τ i ≤ t) w σ

/-- The constant four in the finite Doob inequality for independent signs.
The observation set need not contain the time of the final jump. -/
theorem doob (T : Finset α) (τ : ι → α) (w : ι → ℝ) :
    (∑ σ, maximal T τ w σ ^ 2) / Fintype.card (ι → Bool) ≤ 4 * ∑ i, w i ^ 2 :=
  doob_mask T (fun t i => τ i ≤ t) (fun _ _ h _ hi => hi.trans h) w

end

end GrossCrossings.Directional.ThreeMaximal
