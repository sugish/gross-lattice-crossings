import CoeffBin
import LocalMultiplicity
import PrimitiveOrder

/-!
# From primitive local zero counts to bounds on every Gross frequency bin

The floor bin [n,n+1) is covered by the two right-closed windows
(n-1,n] and (n,n+1]. The bound is uniform in the finite set of ordinates
and therefore remains valid on any subfamily of any height cutoff.
-/

noncomputable section
namespace BinFromLocal

open GrossTail24 Multiplicity24 LocalMultiplicity DirichletCharacter Finset
open scoped Classical

/-- A nonzero weight forces an actual zero. -/
private theorem zero_of_weight {f : ℂ → ℂ} {z : ℂ}
    (hz : (analyticOrderAt f z).toNat ≠ 0) : f z = 0 := by
  by_contra h
  apply hz
  rw [analyticOrderAt_eq_zero.mpr (.inr h)]
  simp

/-- The stripped function has finite support on every compact window.
Equal orders in the open strip transfer this property to the primitive
function, without any additional meromorphicity hypotheses. -/
theorem finite_of_equal_orders (χ : Char24) (f : ℂ → ℂ)
    (ho : ∀ z : ℂ, 0 < z.re → z.re < 1 →
      analyticOrderNatAt (entireL χ) z = analyticOrderNatAt f z) :
    FiniteWeights f := by
  have hA : AnalyticOnNhd ℂ (entireL χ) Set.univ :=
    fun _ _ => analyticAt_entireL χ _
  intro t
  apply (finiteWeights_of_meromorphic hA.meromorphicOn t).subset
  rintro z ⟨⟨⟨_,hz,hu⟩,hi,hj⟩,hn⟩
  have hne : (analyticOrderAt (entireL χ) z).toNat ≠ 0 := by
    change analyticOrderNatAt (entireL χ) z ≠ 0
    rw [ho z hz hu]
    exact hn
  exact ⟨⟨⟨zero_of_weight hne,hz,hu⟩,hi,hj⟩,hne⟩

/-- A finite set of distinct ordinates can sample only part of the
zero weight in the two windows, even when there are multiple zeros. -/
theorem two_windows {f : ℂ → ℂ} (hf : FiniteWeights f) (s : Finset ℝ) (n : ℤ) :
    (∑ t ∈ s with ⌊t⌋ = n, (analyticOrderAt f (point t)).toNat) ≤
      (∑ᶠ z ∈ window f ((n : ℝ)-1), (analyticOrderAt f z).toNat) +
      (∑ᶠ z ∈ window f (n : ℝ), (analyticOrderAt f z).toNat) := by
  let g (z : ℂ) := (analyticOrderAt f z).toNat
  let S := (s.filter (fun t => ⌊t⌋ = n)).image point
  let A := (hf ((n : ℝ)-1)).toFinset
  let B := (hf (n : ℝ)).toFinset
  have hi : Function.Injective point := by
    intro x y h
    simpa using congrArg Complex.im h
  have hsub : S.filter (fun z => g z ≠ 0) ⊆ A ∪ B := by
    intro z hz
    obtain ⟨hz,hg⟩ := mem_filter.mp hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    have ht' : ⌊t⌋ = n := (mem_filter.mp ht).2
    have hlo : (n : ℝ) ≤ t := ht' ▸ Int.floor_le t
    have hhi : t < (n : ℝ) + 1 := ht' ▸ Int.lt_floor_add_one t
    have hw : f (point t) = 0 ∧ 0 < (point t).re ∧ (point t).re < 1 :=
      ⟨zero_of_weight hg, by simp, by norm_num⟩
    rcases lt_or_ge (n : ℝ) t with he | he
    · apply mem_union_right
      exact (hf (n : ℝ)).mem_toFinset.mpr
        ⟨⟨hw, by simpa using he, by simpa using hhi.le⟩,hg⟩
    · apply mem_union_left
      exact (hf ((n : ℝ)-1)).mem_toFinset.mpr
        ⟨⟨hw, by rw [im_point]; linarith, by rw [im_point]; linarith⟩,hg⟩
  rw [finsum_mem_eq_sum _ (hf ((n:ℝ)-1)), finsum_mem_eq_sum _ (hf (n : ℝ))]
  calc
    _ = ∑ z ∈ S, g z := by unfold S; rw [Finset.sum_image hi.injOn]
    _ = ∑ z ∈ S with g z ≠ 0, g z := by rw [Finset.sum_filter_ne_zero]
    _ ≤ ∑ z ∈ A ∪ B, g z := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ ≤ (∑ z ∈ A, g z) + ∑ z ∈ B, g z := by
      rw [← Finset.sum_union_inter]
      exact Nat.le_add_right _ _

theorem single_bound {f : ℂ → ℂ} (hf : FiniteWeights f) (h : LocalBound f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : Finset ℝ) (n : ℤ),
      (∑ t ∈ s with ⌊t⌋ = n, (analyticOrderNatAt f (point t) : ℝ)) ≤
        K * Real.log (2 + |(n : ℝ)|) := by
  obtain ⟨A,hA,hcount⟩ := h
  refine ⟨4*A, by linarith, ?_⟩
  intro s n
  have aux (x : ℝ) (hx : |x| ≤ |(n : ℝ)| + 1) :
      A * Real.log (|x| + 3) ≤ A * (2 * Real.log (2 + |(n:ℝ)|)) := by
    have h' : |x| + 3 ≤ (2 + |(n:ℝ)|)^2 := by nlinarith [abs_nonneg (n:ℝ)]
    have ht := Real.log_le_log (by positivity) h'
    rw [Real.log_pow, Nat.cast_ofNat] at ht
    exact mul_le_mul_of_nonneg_left ht (by linarith)
  have hleft : |(n:ℝ)-1| ≤ |(n:ℝ)| + 1 := by simpa using abs_sub (n : ℝ) 1
  have left := (hcount ((n:ℝ)-1)).trans (aux _ hleft)
  have right := (hcount (n:ℝ)).trans (aux _ (by linarith))
  have hnat := Nat.cast_le (α := ℝ) |>.mpr (two_windows hf s n)
  rw [Nat.cast_add, Nat.cast_sum] at hnat
  unfold analyticOrderNatAt
  exact hnat.trans ((add_le_add left right).trans (le_of_eq (by ring)))

/-- The principal character uses ζ. Every other character uses the
local bound of its primitive inducer. -/
theorem character_bound (hZ : LocalBound riemannZeta)
    (hL : ∀ χ : Char24, 1 < χ.conductor →
      LocalBound (@LFunction χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter))
    (χ : Char24) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : Finset ℝ) (n : ℤ),
      (∑ t ∈ s with ⌊t⌋ = n, (analyticOrderNatAt (entireL χ) (point t) : ℝ)) ≤
        K * Real.log (2 + |(n : ℝ)|) := by
  have go (f : ℂ → ℂ) (h : LocalBound f)
      (ho : ∀ z : ℂ, 0 < z.re → z.re < 1 →
        analyticOrderNatAt (entireL χ) z = analyticOrderNatAt f z) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : Finset ℝ) (n : ℤ),
        (∑ t ∈ s with ⌊t⌋ = n, (analyticOrderNatAt (entireL χ) (point t) : ℝ)) ≤
          K * Real.log (2 + |(n : ℝ)|) := by
    obtain ⟨K,hK,H⟩ := single_bound (finite_of_equal_orders χ f ho) h
    refine ⟨K,hK,fun s n => ?_⟩
    have hpt (t : ℝ) := ho (point t) (by simp) (by norm_num)
    simp_rw [hpt]
    exact H s n
  by_cases hc : χ.conductor = 1
  · exact go _ hZ (fun _ => PrimitiveOrder.conductorOne χ hc)
  · have h₁ : 1 < χ.conductor := by have := χ.conductor_ne_zero; omega
    exact go _ (hL χ h₁) (fun _ => PrimitiveOrder.primitiveOrder χ)

/-- One constant works simultaneously for all finite subsets of all
cutoffs. No enumeration or coverage condition on F is required here. -/
theorem orderBound (hZ : LocalBound riemannZeta)
    (hL : ∀ χ : Char24, 1 < χ.conductor →
      LocalBound (@LFunction χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : ℝ → Finset ℝ, CoeffBin.orderBound F C := by
  choose K hK h using character_bound hZ hL
  refine ⟨∑ χ : Char24, K χ, sum_nonneg (fun χ _ => hK χ), ?_⟩
  intro F r _ n χ
  have hl : 0 ≤ Real.log (2 + |(n:ℝ)|) := Real.log_nonneg (by linarith [abs_nonneg (n:ℝ)])
  exact (h χ (F r) n).trans
    (mul_le_mul_of_nonneg_right (single_le_sum (f := K) (fun ψ _ => hK ψ) (mem_univ χ)) hl)

end BinFromLocal
end

#print axioms BinFromLocal.finite_of_equal_orders
#print axioms BinFromLocal.two_windows
#print axioms BinFromLocal.single_bound
#print axioms BinFromLocal.character_bound
#print axioms BinFromLocal.orderBound
