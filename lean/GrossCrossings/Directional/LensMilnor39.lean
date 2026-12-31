import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Dimension estimates and inverse counting for the BP approach to Problem 7.6

The topological input is stated explicitly as `Detects`. It asks for a complexity
bound for each admissible BP test. This file constructs the tests arithmetically
and controls the number of positive stages with cost at most a given budget.
No monotonicity of the sequence is assumed.
-/

namespace GrossCrossings.Directional.LensMilnor39

open Filter Topology

variable {p r C : ℕ} {T : ℕ → ℕ}

/-- Zero-based indexing of the shifts in the cyclic BP homology tensor. -/
def weight (p i : ℕ) : ℕ := (p - 1) * p ^ i

def carries (p A : ℕ) : ℕ := padicValNat p ((2 * A).choose A)

/-- Finite-dimensional detection input. The valuation, divisibility, and
individual stage inequalities are the hypotheses on the arithmetic box. -/
def Detects (p r : ℕ) (T : ℕ → ℕ) : Prop :=
  ∀ n A u : ℕ, 0 < A → p ^ u ∣ A →
    carries p A * (p ^ r - 1) < p ^ u →
    (∀ i < r, 2 * (A + carries p A * weight p i) + 1 ≤ n) →
    2 * r * A ≤ T n

def loss (p C n : ℕ) : ℕ := C * (Nat.log p n + 1)

def cost (p r : ℕ) : ℕ :=
  2 * r * (1 + weight p (r - 1) + p * ((p ^ r - 1) + 1))

theorem carries_le_log (hp : p.Prime) {A n : ℕ} (ha : 2 * A ≤ n) :
    carries p A ≤ Nat.log p n := by
  unfold carries
  rw [← Nat.factorization_def _ hp,
    Nat.factorization_choose hp (by omega : A ≤ 2 * A)
      (Nat.lt_succ_of_le (Nat.log_mono_right ha))]
  refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
  rw [Nat.card_Ico]
  omega

/-- Choose a power of p just above the required slack. This harmlessly
chooses p even for slack zero. -/
theorem block_exists (hp : p.Prime) (x : ℕ) :
    ∃ u : ℕ, x < p ^ u ∧ p ^ u ≤ p * (x + 1) := by
  refine ⟨Nat.log p x + 1, Nat.lt_pow_succ_log_self hp.one_lt x, ?_⟩
  rw [pow_succ, Nat.mul_comm]
  apply Nat.mul_le_mul_left
  by_cases hx : x = 0
  · simp [hx]
  exact (Nat.pow_log_le_self p hx).trans (Nat.le_succ _)

/-- The lower bound for each stage, obtained from the admissible-test
implication. Small stages are handled by allowing the rounded A to be zero. -/
theorem stage_bound (hp : p.Prime) (h : Detects p r T) (n : ℕ) :
    r * n ≤ T n + loss p (cost p r) n := by
  let L := Nat.log p n
  let w := weight p (r - 1)
  let W := p ^ r - 1
  obtain ⟨u, hM, hM'⟩ := block_exists hp (W * L)
  let M := p ^ u
  let B := (n - 1) / 2
  let A := M * ((B - w * L) / M)
  have hpos : 0 < M := Nat.pow_pos hp.pos
  have ha : A ≤ B - w * L := Nat.mul_div_le _ _
  have hround : B - w * L < A + M := by
    simpa only [A, Nat.mul_add, Nat.mul_one] using Nat.lt_mul_div_succ (B - w * L) hpos
  have hb : n ≤ 2 * B + 2 := by unfold B; omega
  have htest : 2 * r * A ≤ T n := by
    by_cases hz : A = 0
    · simp [hz]
    have hfit : 2 * (A + w * L) + 1 ≤ n := by unfold B at ha; omega
    have hs : carries p A ≤ L := carries_le_log hp (by omega)
    apply h n A u (by omega) (dvd_mul_right M _)
    · rw [Nat.mul_comm]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left W hs) hM
    intro i hi
    have hwi : weight p i ≤ w :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (by omega))
    have hi' : carries p A * weight p i ≤ w * L := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul hwi hs
    omega
  have hslack : 1 + w * L + M ≤ (1 + w + p * (W + 1)) * (L + 1) := by
    calc
      _ ≤ 1 + w * L + p * (W * L + 1) := Nat.add_le_add_left hM' _
      _ ≤ _ := by nlinarith
  have hsize : n ≤ 2 * A + 2 * ((1 + w + p * (W + 1)) * (L + 1)) := by omega
  calc
    _ ≤ r * (2 * A + 2 * ((1 + w + p * (W + 1)) * (L + 1))) :=
      Nat.mul_le_mul_left _ hsize
    _ = 2 * r * A + loss p (cost p r) n := by
      unfold loss cost L W w
      ring
    _ ≤ _ := Nat.add_le_add_right htest _

/-- Number of stages charged to budget t. The lower dimensional inequality
implies that no index beyond t can contribute. -/
def alpha (T : ℕ → ℕ) (t : ℕ) : ℕ :=
  ((Finset.Icc 1 t).filter fun n => T n ≤ t).card

theorem alpha_eq_ncard (hd : ∀ n, 1 ≤ n → n ≤ T n) (t : ℕ) :
    alpha T t = {n : ℕ | 1 ≤ n ∧ T n ≤ t}.ncard := by
  unfold alpha
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (hd n h.1).trans h.2⟩, h.2⟩⟩

/-- Counting inequalities even when the sequence of complexities is not monotone. -/
theorem alpha_bounds (hr : 0 < r)
    (hd : ∀ n, 1 ≤ n → n ≤ T n ∧ T n ≤ r * n)
    (h : ∀ n, 1 ≤ n → r * n ≤ T n + loss p C n) (t : ℕ) :
    t / r ≤ alpha T t ∧ alpha T t ≤ (t + loss p C t) / r := by
  constructor
  · rw [show t / r = (Finset.Icc 1 (t / r)).card by rw [Nat.card_Icc, Nat.add_sub_cancel]]
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hn1, hnt⟩ := Finset.mem_Icc.mp hn
    have hle : T n ≤ t := (hd n hn1).2.trans (by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hr).mp hnt)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, (hd n hn1).1.trans hle⟩, hle⟩
  · let B := (t + loss p C t) / r
    change alpha T t ≤ B
    have he : B = (Finset.Icc 1 B).card := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [he]
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hn', hnt⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnt'⟩ := Finset.mem_Icc.mp hn'
    refine Finset.mem_Icc.mpr ⟨hn1, (Nat.le_div_iff_mul_le hr).mpr ?_⟩
    rw [Nat.mul_comm]
    exact (h n hn1).trans (Nat.add_le_add hnt
      (Nat.mul_le_mul_left C (Nat.succ_le_succ (Nat.log_mono_right hnt'))))

private theorem log_square_le (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log p n + 1) ^ 2 ≤ 4 * n := by
  have h : ∀ l : ℕ, (l + 1) ^ 2 ≤ 4 * p ^ l := by
    intro l
    induction l with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ p k]
      have hp2 := hp.two_le
      have h2 := Nat.mul_le_mul_left (p ^ k) hp.two_le
      by_cases hk : k = 0
      · subst k
        norm_num
        omega
      by_cases hk' : k = 1
      · subst k
        norm_num
        nlinarith
      have hk2 : 2 ≤ k := by omega
      nlinarith
  exact (h (Nat.log p n)).trans (Nat.mul_le_mul_left 4 (Nat.pow_log_le_self p (Nat.ne_of_gt hn)))

theorem loss_limit (hp : p.Prime) (C : ℕ) :
    Tendsto (fun n : ℕ => (loss p C n : ℝ) / n) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (4 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).sqrt
  have hl : Tendsto (fun n : ℕ => ((Nat.log p n : ℝ) + 1) / n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    · exact Eventually.of_forall (fun n => by positivity)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
    have hh : ((Nat.log p n : ℝ) + 1) ^ 2 ≤ 4 * n := by
      exact_mod_cast log_square_le hp hn
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [div_pow]
    field_simp
    simpa only [mul_comm (n : ℝ) 4] using hh
  simpa [loss, mul_div_assoc] using hl.const_mul (C : ℝ)

private theorem squeeze_ratio {a b : ℕ} {F : ℕ → ℕ} (hp : p.Prime) (ha : 0 < a)
    (h₁ : ∀ n, 1 ≤ n → b * n ≤ a * F n + loss p C n)
    (h₂ : ∀ n, 1 ≤ n → a * F n ≤ b * n + loss p C n) :
    Tendsto (fun n : ℕ => (F n : ℝ) / n) atTop (𝓝 ((b : ℝ) / a)) := by
  have he := loss_limit hp C
  have hl : Tendsto (fun n : ℕ => (b : ℝ) - (loss p C n : ℝ) / n) atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds (x := (b : ℝ))).sub he
  have hu : Tendsto (fun n : ℕ => (b : ℝ) + (loss p C n : ℝ) / n) atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds (x := (b : ℝ))).add he
  have hf : Tendsto (fun n : ℕ => (a : ℝ) * F n / n) atTop (𝓝 b) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn']
      exact_mod_cast h₁ n hn
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
    rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hn', sub_le_iff_le_add]
    exact_mod_cast h₂ n hn
  have ha' : (a : ℝ) ≠ 0 := by positivity
  simpa only [mul_div_assoc, mul_div_cancel_left₀ _ ha'] using hf.div_const (a : ℝ)

theorem stage_limit (hp : p.Prime)
    (hd : ∀ n, 1 ≤ n → T n ≤ r * n) (h : Detects p r T) :
    Tendsto (fun n : ℕ => (T n : ℝ) / n) atTop (𝓝 (r : ℝ)) := by
  have hl : ∀ n, 1 ≤ n → r * n ≤ 1 * T n + loss p (cost p r) n := by
    intro n _
    simpa using stage_bound hp h n
  have hu : ∀ n, 1 ≤ n → 1 * T n ≤ r * n + loss p (cost p r) n := by
    intro n hn
    rw [one_mul]
    exact (hd n hn).trans (Nat.le_add_right _ _)
  simpa using squeeze_ratio hp (by decide : 0 < 1) hl hu

/-- A logarithmic bound for the inverse count, with no monotonicity assumption. -/
theorem inverse_limit (hp : p.Prime) (hr : 0 < r)
    (hd : ∀ n, 1 ≤ n → n ≤ T n ∧ T n ≤ r * n)
    (h : ∀ n, 1 ≤ n → r * n ≤ T n + loss p C n) :
    Tendsto (fun t : ℕ => (alpha T t : ℝ) / t) atTop (𝓝 (1 / (r : ℝ))) := by
  have hb := alpha_bounds hr hd h
  have hc (t : ℕ) : loss p C t + r ≤ loss p (C + r) t := by
    unfold loss
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _
  have hl : ∀ t, 1 ≤ t → 1 * t ≤ r * alpha T t + loss p (C + r) t := by
    intro t _
    have h₁ := Nat.mul_le_mul_left r (hb t).1
    have h₂ := Nat.lt_mul_div_succ t hr
    rw [Nat.mul_add, Nat.mul_one] at h₂
    have h₃ := hc t
    rw [one_mul]
    omega
  have hu : ∀ t, 1 ≤ t → r * alpha T t ≤ 1 * t + loss p (C + r) t := by
    intro t _
    have h₁ := (Nat.le_div_iff_mul_le hr).mp (hb t).2
    rw [Nat.mul_comm] at h₁
    have h₂ := hc t
    rw [one_mul]
    omega
  simpa using squeeze_ratio hp hr hl hu

/-- Conditional sequential growth theorem, with the count taken over the
full set of positive integers as in the question. -/
theorem milnor_limit (hp : p.Prime) (hr : 2 ≤ r)
    (hd : ∀ n, 1 ≤ n → n ≤ T n ∧ T n ≤ r * n) (h : Detects p r T) :
    Tendsto (fun t : ℕ => ({n : ℕ | 1 ≤ n ∧ T n ≤ t}.ncard : ℝ) / t)
      atTop (𝓝 (1 / (r : ℝ))) := by
  simp_rw [← alpha_eq_ncard (fun n hn => (hd n hn).1)]
  exact inverse_limit hp (by omega) hd (fun n _ => stage_bound hp h n)

#print axioms stage_bound
#print axioms stage_limit
#print axioms milnor_limit

end GrossCrossings.Directional.LensMilnor39
