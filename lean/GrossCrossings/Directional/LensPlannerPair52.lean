import GrossCrossings.Directional.LensSphere31

/-! # Pairing continuous weighted labels for odd order

Two nonnegative multiples of p-th roots of unity cannot cancel unless
both are zero. Taking p-th powers turns a purported cancellation into
an equality between a nonnegative real number and a nonpositive one.
The labels themselves need not be continuous or even uniquely defined
at zero. The paired tuple uses only the weighted components.
-/

noncomputable section
namespace GrossCrossings.Directional.LensPlannerPair52

open LensSphere31

variable {p n K : ℕ}

/-- The closed rays through odd-order roots of unity contain no opposite
nonzero vectors. -/
theorem sum_zero (hp : Odd p) {x y : ℂ}
    (hx : ∃ t : ℝ, 0 ≤ t ∧ ∃ g : C p, x = (t : ℂ) * (g.val : ℂ))
    (hy : ∃ u : ℝ, 0 ≤ u ∧ ∃ h : C p, y = (u : ℂ) * (h.val : ℂ))
    (hxy : x+y = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨t,ht,g,rfl⟩ := hx
  obtain ⟨u,hu,h,rfl⟩ := hy
  have root (a : C p) : (a.val : ℂ)^p = 1 := (mem_rootsOfUnity' p a.val).mp a.property
  have he := congrArg (fun z : ℂ => z^p) (eq_neg_of_add_eq_zero_left hxy)
  rw [hp.neg_pow, mul_pow, mul_pow, root, root, mul_one, mul_one, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, ← Complex.ofReal_neg] at he
  have hreal : t^p = -(u^p) := Complex.ofReal_injective he
  have ht0 : t = 0 := by
    by_contra hn
    have hpos := pow_pos (lt_of_le_of_ne ht (Ne.symm hn)) p
    exact hpos.not_ge (hreal.le.trans (neg_nonpos.mpr (pow_nonneg hu p)))
  rw [ht0, Complex.ofReal_zero, zero_mul] at hxy ⊢
  exact ⟨rfl, (zero_add _).symm.trans hxy⟩

/-- Pair slot i in the first half with slot i in the second half. -/
def merge (v : Fin (2*K) → ℂ) (i : Fin K) : ℂ :=
  v ⟨i.val,by omega⟩ + v ⟨K+i.val,by omega⟩

theorem merge_ne (hp : Odd p) (v : Fin (2*K) → ℂ) (hv : v ≠ 0)
    (hw : ∀ j, ∃ t : ℝ, 0 ≤ t ∧ ∃ g : C p, v j = (t : ℂ) * (g.val : ℂ)) :
    merge v ≠ 0 := by
  intro he
  have h (i : Fin K) : v ⟨i.val,by omega⟩ = 0 ∧ v ⟨K+i.val,by omega⟩ = 0 :=
    sum_zero hp (hw _) (hw _) (congrFun he i)
  apply hv
  funext j
  change v j = 0
  by_cases hj : j.val < K
  · exact (h ⟨j.val,hj⟩).1
  · have hr := (h ⟨j.val-K,by omega⟩).2
    have hj' : (⟨K+(j.val-K),by omega⟩ : Fin (2*K)) = j := Fin.ext (by dsimp; omega)
    exact (congrArg v hj').symm.trans hr

theorem continuous_merge {X : Type*} [TopologicalSpace X] {f : X → Fin (2*K) → ℂ}
    (hf : Continuous f) : Continuous (fun z => merge (f z)) :=
  continuous_pi fun i =>
    ((continuous_apply (⟨i.val,by omega⟩ : Fin (2*K))).comp hf).add
      ((continuous_apply (⟨K+i.val,by omega⟩ : Fin (2*K))).comp hf)

/-- Compress 2K weighted difference labels to K continuous complex
coordinates with no common zero, preserving the difference character. -/
theorem compress [NeZero p] (hp : Odd p) (f : S n × S n → Fin (2*K) → ℂ)
    (hf : Continuous f) (hn : ∀ z, f z ≠ 0)
    (he : ∀ (a b : C p) x y j, f (a • x,b • y) j = ((a⁻¹*b).val : ℂ) * f (x,y) j)
    (hw : ∀ z j, ∃ t : ℝ, 0 ≤ t ∧ ∃ g : C p, f z j = (t : ℂ) * (g.val : ℂ)) :
    ∃ g : S n × S n → Fin K → ℂ, Continuous g ∧ (∀ z, g z ≠ 0) ∧
      ∀ (a b : C p) x y j, g (a • x,b • y) j = ((a⁻¹*b).val : ℂ) * g (x,y) j := by
  refine ⟨fun z => merge (f z), continuous_merge hf, fun z => merge_ne hp _ (hn z) (hw z), ?_⟩
  intro a b x y j
  simp only [merge, he, mul_add]

#print axioms sum_zero
#print axioms merge_ne
#print axioms continuous_merge
#print axioms compress

end GrossCrossings.Directional.LensPlannerPair52
