import GrossProjection24

/-!
# Local jump criterion for infinitely many nonzero residues
This route needs only a local pointwise explicit formula on the two sides
of 17. No rate in the height, twist asymptotic, or assertion at 17 is used.
-/
noncomputable section
namespace LocalJump
open ArithmeticFunction Filter Topology GrossSeries24 GrossTail24
open Classical

def psi (a : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range ⌈x⌉₊, if n % 24 = a then vonMangoldt n else 0

def total (x : ℝ) : ℝ := psi 13 (3*x) + psi 17 x + psi 19 (5*x) + psi 23 (25*x)

theorem mono (a : ℕ) : Monotone (psi a) := by
  intro x y hxy
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.ceil_mono hxy))
    (by intro n _ _; split <;> simp [vonMangoldt_nonneg])

theorem jump {x y : ℝ} (hx : x < 17) (hy : 17 < y) :
    total x + Real.log 17 ≤ total y := by
  have h : psi 17 x + Real.log 17 ≤ psi 17 y := by
    have hx' : ⌈x⌉₊ ≤ 17 := Nat.ceil_le.mpr (by norm_num; exact hx.le)
    have hy' : 17 < ⌈y⌉₊ := Nat.lt_ceil.mpr (by norm_num; exact hy)
    let f (n : ℕ) := if n % 24 = 17 then vonMangoldt n else 0
    have h₁ : (∑ n ∈ Finset.range ⌈x⌉₊, f n) ≤ ∑ n ∈ Finset.range 17, f n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hx')
        (by intro n _ _; unfold f; split <;> simp [vonMangoldt_nonneg])
    have h₂ : (∑ n ∈ Finset.range (17+1), f n) ≤ ∑ n ∈ Finset.range ⌈y⌉₊, f n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hy')
        (by intro n _ _; unfold f; split <;> simp [vonMangoldt_nonneg])
    have hf : f 17 = Real.log 17 := by
      simp [f, vonMangoldt_apply_prime (show Nat.Prime 17 by decide)]
    rw [Finset.sum_range_succ, hf] at h₂
    exact (add_le_add_left h₁ _).trans h₂
  have h13 : psi 13 (3*x) ≤ psi 13 (3*y) := mono _ (by linarith)
  have h19 : psi 19 (5*x) ≤ psi 19 (5*y) := mono _ (by linarith)
  have h23 : psi 23 (25*x) ≤ psi 23 (25*y) := mono _ (by linarith)
  unfold total
  linarith

/-- Even continuity at 17 of an extension from the punctured interval is impossible. -/
theorem no_extension (g : ℝ → ℝ) (hg : ContinuousAt g 17)
    (he : ∀ᶠ x in 𝓝[≠] (17:ℝ), total x = g x) : False := by
  have hl := he.filter_mono (nhdsLT_le_nhdsNE (a := (17:ℝ)))
  have hr := he.filter_mono (nhdsGT_le_nhdsNE (a := (17:ℝ)))
  have h : Real.log 17 ≤ 0 := by
    have hh : g 17 + Real.log 17 ≤ g 17 := by
      have h1 : Tendsto g (𝓝[<] (17:ℝ)) (𝓝 (g 17)) := hg.continuousWithinAt
      refine le_of_tendsto (h1.add_const _) ?_
      filter_upwards [hl, self_mem_nhdsWithin] with x ex hx
      have h2 : Tendsto g (𝓝[>] (17:ℝ)) (𝓝 (g 17)) := hg.continuousWithinAt
      refine ge_of_tendsto h2 ?_
      filter_upwards [hr, self_mem_nhdsWithin] with y ey hy
      rw [← ex, ← ey]
      exact jump hx hy
    linarith
  exact (Real.log_pos (by norm_num : (1:ℝ)<17)).not_ge h

def support : Set ℂ := {s | 0 < s.re ∧ s.re < 1 ∧ four coeff s ≠ 0}
def term (s : ℂ) (x : ℝ) : ℂ := Complex.exp (s * (Real.log x : ℂ)) * four coeff s

/-- Truncations and a continuous remainder. Only equality in the limit
on a punctured neighborhood is required. Zeros use a union of supports. -/
structure LocalFormula where
  Z : ℕ → Finset ℂ
  strip : ∀ n, ∀ s ∈ Z n, 0 < s.re ∧ s.re < 1
  cover : ∀ s ∈ support, ∀ᶠ n in atTop, s ∈ Z n
  smooth : ℝ → ℝ
  cont : ContinuousAt smooth 17
  expansion : ∀ᶠ x in 𝓝[≠] (17:ℝ),
    Tendsto (fun n => smooth x + (∑ s ∈ Z n, term s x).re) atTop (𝓝 (total x))

theorem infinite (F : LocalFormula) : support.Infinite := by
  intro h
  let S := h.toFinset
  have hc : ∀ᶠ n in atTop, S ⊆ F.Z n := by
    have H : ∀ᶠ n in atTop, ∀ s ∈ S, s ∈ F.Z n :=
      (S.eventually_all).mpr fun s hs => F.cover s (h.mem_toFinset.mp hs)
    exact H.mono (fun n hn s hs => hn s hs)
  let g (x : ℝ) := F.smooth x + (∑ s ∈ S, term s x).re
  have hg : ContinuousAt g 17 := by
    have H := F.cont
    unfold g term
    fun_prop (disch := norm_num)
  apply no_extension g hg
  filter_upwards [F.expansion] with x hx
  have H : Tendsto (fun _ : ℕ => g x) atTop (𝓝 (total x)) := by
    refine hx.congr' ?_
    filter_upwards [hc] with n hn
    have e : (∑ s ∈ S, term s x) = ∑ s ∈ F.Z n, term s x := by
      apply Finset.sum_subset hn
      intro s hs hs'
      have hz : four coeff s = 0 := by
        by_contra hne
        exact hs' (h.mem_toFinset.mpr ⟨(F.strip n s hs).1, (F.strip n s hs).2, hne⟩)
      simp [term,hz]
    unfold g
    rw [e]
  exact tendsto_nhds_unique H tendsto_const_nhds

theorem theta_from_local (F : LocalFormula) :
    sSup (Complex.re '' unequal) = 1/2 := by
  obtain ⟨s, hs, hu, hne⟩ := (infinite F).nonempty
  exact theta ⟨s, GrossProjection24.projection hs hu hne⟩

end LocalJump
end

#print axioms LocalJump.jump
#print axioms LocalJump.no_extension
#print axioms LocalJump.infinite
#print axioms LocalJump.theta_from_local
