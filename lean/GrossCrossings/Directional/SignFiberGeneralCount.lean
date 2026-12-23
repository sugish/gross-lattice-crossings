import GrossCrossings.Directional.SignFiberGeneralLaws

/-!
# From an arithmetic counting estimate to both product centers

For a fixed positive density 1/c take the counting function of the
selected entries. The input below is the usual prime-counting estimate
with an O(x/log² x) remainder, together with indexing. All inversion
steps are proved here. The counting estimate itself is external.
-/

namespace GrossCrossings.Directional.SignFiberGeneral

open Filter Topology Real
noncomputable section

variable {p N : ℕ → ℕ} {c : ℝ}

/-- Values at positive integers suffice. The function N counts entries
up to and including its argument. -/
structure CountBound (p N : ℕ → ℕ) (c : ℝ) : Prop where
  mono : StrictMono p
  pos : ∀ i, 0 < p i
  cpos : 0 < c
  indexed : ∀ᶠ i in atTop, N (p i) = i + 1
  count : ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℕ in atTop,
    |(N x : ℝ) - (x:ℝ) / (c * log x)| ≤ D * ((x:ℝ) / (log x)^2)

/-- Inverting the count at x reduces the error to a constant in units
of c n. The main logarithm on the right is still log x. -/
private theorem invert {x n D : ℝ} (hc : 0 < c) (hd : 0 < D)
    (hn : 0 < n) (hx : 0 < x) (hl : 2*c*D < log x)
    (he : |n - x / (c * log x)| ≤ D * (x / (log x)^2)) :
    x ≤ 2*c*n * log x ∧ |x/(c*n) - log x| ≤ 2*c*D := by
  have hp : 0 < log x := (by positivity : 0 < 2*c*D).trans hl
  have h₀ := mul_le_mul_of_nonneg_right he (mul_pos hc hp).le
  rw [← abs_of_pos (mul_pos hc hp), ← abs_mul, abs_of_pos (mul_pos hc hp),
    sub_mul, div_mul_cancel₀ _ (mul_pos hc hp).ne'] at h₀
  have h₁ : D * (x / (log x)^2) * (c * log x) = c*D*x / log x := by field_simp
  rw [h₁] at h₀
  have h₂ : c*D*x / log x ≤ x/2 := by
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hl.le hx.le]
  have h₃ : x ≤ 2*c*n * log x := by linarith only [(abs_le.mp h₀).1, h₂]
  refine ⟨h₃, ?_⟩
  rw [div_sub' (mul_pos hc hn).ne', abs_div, abs_of_pos (mul_pos hc hn),
    div_le_iff₀ (mul_pos hc hn)]
  rw [abs_sub_comm, show c*n*log x = n*(c*log x) by ring]
  refine h₀.trans ((div_le_iff₀ hp).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left h₃ (mul_pos hc hd).le]

/-- Replace log x by log n with a log log n allowance. -/
private theorem compare_logs {x n : ℝ} (hc : 0 < c)
    (hn : 1 < n) (hnx : n ≤ x) (hb : x ≤ 2*c*n*log x)
    (hsmall : log (log x) / log x < 1/2)
    (hc₁ : log (2*c) ≤ log n)
    (hc₂ : log (2*c) + log 4 ≤ log (log n)) :
    0 ≤ log x - log n ∧ log x - log n ≤ 2 * log (log n) := by
  have hp := zero_lt_one.trans hn
  have hx := hp.trans_le hnx
  have hl := log_pos (hn.trans_le hnx)
  have h₀ := log_le_log hx hb
  rw [log_mul (by positivity) hl.ne', log_mul (by positivity) hp.ne'] at h₀
  rw [div_lt_iff₀ hl] at hsmall
  have h₁ : log x ≤ 4 * log n := by linarith
  have h₂ := log_le_log hl h₁
  rw [log_mul (by norm_num) (log_pos hn).ne'] at h₂
  exact ⟨sub_nonneg.mpr (log_le_log hp hnx), by linarith only [h₀,h₂,hc₂]⟩

/-- The fixed-modulus counting theorem implies the entry hypothesis in
the selected-prime note. No uniformity in the modulus is used. -/
theorem CountBound.entries (h : CountBound p N c) : EntryBound p c := by
  obtain ⟨D, hd, he⟩ := h.count
  have hc := h.cpos
  have hp := h.mono.tendsto_atTop
  have hl : Tendsto (fun i => log (p i : ℝ)) atTop atTop := log_r.comp hp
  have hg : Tendsto (fun i : ℕ => G (i+1)) atTop atTop := G_top.comp (tendsto_add_atTop_nat 1)
  have hn : Tendsto (fun i : ℕ => log ((i:ℝ)+1)) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      log_r.comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun i => log (log (p i:ℝ)) / log (p i:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  have hmin : ∀ i, i + 1 ≤ p i := by
    intro i
    induction i with
    | zero => exact h.pos 0
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (h.mono (Nat.lt_succ_self _)))
  refine ⟨h.mono, h.pos, hc, 3, by norm_num, ?_⟩
  filter_upwards [h.indexed, hp.eventually he, hl.eventually_gt_atTop (2*c*D),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    hn.eventually_ge_atTop (log (2*c)), hg.eventually_ge_atTop (log (2*c) + log 4),
    hg.eventually_ge_atTop (2*c*D), eventually_gt_atTop 0]
    with i hi hi' h₀ h₁ h₂ h₃ h₄ h₅
  have hn' : 1 < (i:ℝ) + 1 := lt_add_of_pos_left _ (Nat.cast_pos.mpr h₅)
  have hnx : (i:ℝ)+1 ≤ p i := by exact_mod_cast hmin i
  rw [hi, Nat.cast_add, Nat.cast_one] at hi'
  obtain ⟨hb, hv⟩ := invert hc hd (zero_lt_one.trans hn') (Nat.cast_pos.mpr (h.pos i)) h₀ hi'
  rw [G, Nat.cast_add, Nat.cast_one] at h₃ h₄ ⊢
  obtain ⟨hu, hw⟩ := compare_logs hc hn' hnx hb h₁ h₂ h₃
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The complete analytic input to the product theorem may therefore
be given in the form of a counting function. -/
theorem CountBound.centers (h : CountBound p N c) :
    ∃ m n : ℕ → ℕ, Cross p full m ∧ Cross p edge n ∧
      Tendsto (fun r : ℕ => (2:ℝ)^(r-1) / (μ p full m r * log (μ p full m r)))
        atTop (𝓝 (c*SignFiberLocation.dStar)) ∧
      Tendsto (fun r : ℕ => (2:ℝ)^(r-1) / (μ p edge n r * log (μ p edge n r)))
        atTop (𝓝 (c*SignFiberLocation.dStar)) ∧
      Tendsto (fun r : ℕ => μ p full m r - μ p edge n r -
        ((3/2) * log r - log (8 * √(2/π))) / SignFiberWindow.θ) atTop (𝓝 0) :=
  h.entries.centers

end
end GrossCrossings.Directional.SignFiberGeneral
