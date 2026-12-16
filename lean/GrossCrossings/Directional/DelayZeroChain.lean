import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Consecutive moduli without an exceptional zero

The input is a nested family of sets of real zeros below one, and
uniqueness in a wider open region. No analytic zero-free region or
prime number theorem is assumed by the abstract propagation argument.
-/

namespace GrossCrossings.Directional.DelayZeroChain

open Filter Topology

variable {S : ℕ → Set ℝ} {c : ℕ → ℝ}

/-- If every sufficiently late window contains a bad index, a single
exceptional value must recur above cutoffs tending to one. -/
theorem propagation {f g : ℕ → ℝ} {u : ℕ → ℕ}
    (hs : Monotone S) (hb : ∀ n, ∀ β ∈ S n, β < 1)
    (hu : ∀ n, (S n ∩ Set.Ioi (g n)).Subsingleton)
    (hf : Tendsto f atTop (𝓝 1))
    (hw : ∀ᶠ n in atTop, n ≤ u n ∧ ∀ m, n ≤ m → m ≤ u n → g m < f n) :
    ∃ᶠ n in atTop, ∀ m, n < m → m ≤ u n → ∀ β ∈ S m, β < f m := by
  intro hbad
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hbad.and hw)
  have step (n : ℕ) (hn : N ≤ n) :
      ∃ m, n < m ∧ m ≤ u n ∧ ∃ β ∈ S m, f m ≤ β := by
    have h := (hN n hn).1
    push Not at h
    exact h
  obtain ⟨n,hn,_,β,hβ,hfβ⟩ := step N le_rfl
  have recur (j : ℕ) : ∃ m, N ≤ m ∧ j ≤ m ∧ β ∈ S m ∧ f m ≤ β := by
    induction j with
    | zero => exact ⟨n, hn.le, Nat.zero_le _, hβ, hfβ⟩
    | succ j ih =>
      obtain ⟨m,hm,hj,hmβ,hmf⟩ := ih
      obtain ⟨k,hk,hku,γ,hγ,hfγ⟩ := step m hm
      have hNk := hm.trans hk.le
      have hβk := hs hk.le hmβ
      have h₁ := (hN m hm).2.2 k hk.le hku
      have h₂ := (hN k hNk).2.2 k le_rfl (hN k hNk).2.1
      have he : β = γ := hu k ⟨hβk,h₁.trans_le hmf⟩ ⟨hγ,h₂.trans_le hfγ⟩
      exact ⟨k,hNk,Nat.succ_le_of_lt (hj.trans_lt hk),hβk,he.symm ▸ hfγ⟩
  obtain ⟨j,hj⟩ := eventually_atTop.mp (hf.eventually_const_lt (hb n β hβ))
  obtain ⟨m,_,hjm,_,hm⟩ := recur j
  exact (not_lt.mpr hm) (hj m hjm)

/-- The larger region is open. At the narrower cutoff we also exclude
equality, so the conclusion covers either endpoint convention. -/
def UniqueRegion (S : ℕ → Set ℝ) (c : ℕ → ℝ) : Prop :=
  ∀ n, (S n ∩ Set.Ioi (1 - 1 / (13 * (c n + Real.log 3)))).Subsingleton

def Clear (S : ℕ → Set ℝ) (c : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ β ∈ S n, β < 1 - 1 / (100 * c n)

/-- Variable right endpoints are allowed. The available ratio between
the logarithms of the moduli is any limiting value below 100/13. -/
theorem clear_windows {u : ℕ → ℕ} {a : ℝ}
    (hs : Monotone S) (hb : ∀ n, ∀ β ∈ S n, β < 1) (hu : UniqueRegion S c)
    (hm : Monotone c) (hc : Tendsto c atTop atTop)
    (hr : Tendsto (fun n => c (u n) / c n) atTop (𝓝 a)) (ha : a < 100 / 13)
    (hle : ∀ᶠ n in atTop, n ≤ u n) :
    ∃ᶠ n in atTop, ∀ m, n < m → m ≤ u n → Clear S c m := by
  have hf : Tendsto (fun n => 1 - 1 / (100 * c n)) atTop (𝓝 1) := by
    have h₁ : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [sub_zero] using h₁.sub (h₁.div_atTop (hc.const_mul_atTop (by norm_num : (0:ℝ) < 100)))
  apply propagation hs hb hu hf
  have hlog : Tendsto (fun n => Real.log 3 / c n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hc
  have hlim := (hr.add hlog).eventually_lt_const (show a + 0 < 100 / 13 by linarith)
  filter_upwards [hle, hc.eventually (eventually_gt_atTop 0), hlim] with n hn hpos htop
  refine ⟨hn, ?_⟩
  intro m hnm hmu
  change 1 - 1 / (13 * (c m + Real.log 3)) < 1 - 1 / (100 * c n)
  apply sub_lt_sub_left
  apply one_div_lt_one_div_of_lt
  · exact mul_pos (by norm_num) (add_pos (hpos.trans_le (hm hnm)) (Real.log_pos (by norm_num)))
  · rw [← add_div, div_lt_iff₀ hpos] at htop
    linarith only [htop, hm hmu]

/-- Adjacent logarithms of ratio tending to one suffice for infinitely
many individual moduli with no zero in the narrow closed region. -/
theorem clear_infinite
    (hs : Monotone S) (hb : ∀ n, ∀ β ∈ S n, β < 1) (hu : UniqueRegion S c)
    (hm : Monotone c) (hc : Tendsto c atTop atTop)
    (hr : Tendsto (fun n => c (n + 1) / c n) atTop (𝓝 1)) :
    {n | Clear S c n}.Infinite := by
  have hw := clear_windows (u := fun n => n + 1) hs hb hu hm hc hr (by norm_num)
    (Eventually.of_forall (fun n => Nat.le_succ n))
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n,hn,h⟩ := frequently_atTop.mp hw N
  exact ⟨n+1,h _ (Nat.lt_succ_self n) le_rfl,hn.trans_lt (Nat.lt_succ_self n)⟩

/-- For any positive linear asymptotic, there are arbitrarily late
whole windows N < n ≤ 7N of clear moduli. In the primorial application
the limiting coefficient is 25. -/
theorem clear_sevenfold {b : ℝ} (hpos : 0 < b)
    (hs : Monotone S) (hb : ∀ n, ∀ β ∈ S n, β < 1) (hu : UniqueRegion S c)
    (hm : Monotone c) (hc : Tendsto (fun n => c n / n) atTop (𝓝 b)) :
    ∀ A : ℕ, ∃ N ≥ A, ∀ n : ℕ, N < n → n ≤ 7 * N → Clear S c n := by
  have htop : Tendsto c atTop atTop := by
    have h := hc.pos_mul_atTop hpos (tendsto_natCast_atTop_atTop (R := ℝ))
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  have h7 : Tendsto (fun n : ℕ => 7*n) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show n ≤ 7*n by omega) tendsto_id
  have hr : Tendsto (fun n => c (7*n) / c n) atTop (𝓝 7) := by
    have h := ((hc.comp h7).div hc hpos.ne').const_mul (7:ℝ)
    rw [div_self hpos.ne', mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ), htop.eventually (eventually_gt_atTop 0)] with n hn hc'
    change 7 * ((c (7*n) / ((7*n:ℕ):ℝ)) / (c n / (n:ℝ))) = c (7*n) / c n
    have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast
    field_simp
  exact frequently_atTop.mp (clear_windows (u := (7 * ·)) hs hb hu hm htop hr
    (by norm_num) (Eventually.of_forall (fun n => by omega)))

end GrossCrossings.Directional.DelayZeroChain
