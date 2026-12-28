import GrossCrossings.Directional.SimultaneousGraph
import GrossCrossings.Directional.SimultaneousMatrix

/-!
# The complete list of weights for the two stars and the axial direction

Here the outer products are taken before conjugation by the critical
metric. The uniqueness calculation uses three sets of matrix entries.
-/

namespace GrossCrossings.Directional.SimultaneousMatrix

open Matrix
noncomputable section

variable {m : ℕ}

def axis (m : ℕ) : Idx m → ℝ := coordinates 1 (fun _ => 0)

def branch (i : Fin m) : Idx m → ℝ :=
  coordinates 0 (fun j => if j = i then 1 else 0)

def other (i : Fin m) : Idx m → ℝ := axis m - branch i

def family (a b : Fin m → ℝ) (c : ℝ) : Matrix (Idx m) (Idx m) ℝ :=
  (∑ i, a i • vecMulVec (branch i) (branch i)) +
  (∑ i, b i • vecMulVec (other i) (other i)) + c • vecMulVec (axis m) (axis m)

theorem family_head (a b : Fin m → ℝ) (c : ℝ) :
    family a b c (.inl ()) (.inl ()) = (∑ i, b i) + c := by
  simp [family, Matrix.sum_apply, vecMulVec, branch, other, axis, coordinates]

theorem family_cross (a b : Fin m → ℝ) (c : ℝ) (j : Fin m) :
    family a b c (.inl ()) (.inr j) = -b j := by
  simp [family, Matrix.sum_apply, vecMulVec, branch, other, axis, coordinates,
    mul_ite, Finset.sum_neg_distrib]

theorem family_cross' (a b : Fin m → ℝ) (c : ℝ) (j : Fin m) :
    family a b c (.inr j) (.inl ()) = -b j := by
  simp [family, Matrix.sum_apply, vecMulVec, branch, other, axis, coordinates,
    mul_ite, Finset.sum_neg_distrib]

theorem family_leaf (a b : Fin m → ℝ) (c : ℝ) (i j : Fin m) :
    family a b c (.inr i) (.inr j) = if i = j then a i + b i else 0 := by
  by_cases h : i = j
  · subst j
    simp [family, Matrix.sum_apply, vecMulVec, branch, other, axis, coordinates,
      ite_mul, mul_ite]
  · simp [family, Matrix.sum_apply, vecMulVec, branch, other, axis, coordinates,
      ite_mul, mul_ite, h, Ne.symm h]

/-- Independence even after adjoining the axial outer product. -/
theorem family_injective {a b a' b' : Fin m → ℝ} {c c' : ℝ}
    (h : family a b c = family a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  have hb : b = b' := by
    funext j
    simpa [family_cross] using congrArg (fun A => A (.inl ()) (.inr j)) h
  subst b'
  have ha : a = a' := by
    funext j
    simpa [family_leaf] using congrArg (fun A => A (.inr j) (.inr j)) h
  have hc : c = c' := by
    simpa [family_head] using congrArg (fun A => A (.inl ()) (.inl ())) h
  exact ⟨ha, rfl, hc⟩

theorem equal_weights (m : ℕ) :
    family (fun _ => weight m) (fun _ => weight m) 0 = normal m := by
  ext i j
  cases i <;> cases j
  · rename_i p q
    cases p
    cases q
    simp [family_head, normal, raw, mul_comm]
  · rename_i p j
    cases p
    simp [family_cross, normal, raw]
  · rename_i i q
    cases q
    simp [family_cross', normal, raw]
  rename_i i j
  by_cases h : i = j <;> simp [family_leaf, normal, raw, h, mul_two]

theorem all_weights {a b : Fin m → ℝ} {c : ℝ} :
    family a b c = normal m ↔
      a = (fun _ => weight m) ∧ b = (fun _ => weight m) ∧ c = 0 := by
  constructor
  · exact fun h => family_injective (h.trans (equal_weights m).symm)
  · rintro ⟨rfl, rfl, rfl⟩
    exact equal_weights m

theorem axis_value (m : ℕ) :
    axis m ⬝ᵥ (metric m *ᵥ axis m) = 4 / ((m:ℝ)+1) := by
  rw [axis, form]
  norm_num

theorem branch_value (i : Fin m) :
    branch i ⬝ᵥ (metric m *ᵥ branch i) = 1 := by
  rw [branch, form]
  simp [ite_pow, add_comm]
  field_simp
  positivity

theorem other_value (i : Fin m) :
    other i ⬝ᵥ (metric m *ᵥ other i) = 1 := by
  have h : other i = coordinates 1 (fun j => if j = i then -1 else 0) := by
    funext j
    cases j <;> simp [other, axis, branch, coordinates]
    split <;> simp
  rw [h, form]
  simp [ite_pow, add_comm]
  field_simp
  ring

theorem integer_short (hm : m = 3 ∨ m = 4) (a : ℤ) (v : Fin m → ℤ) :
    let y := coordinates (a : ℝ) (fun j => (v j : ℝ))
    y ⬝ᵥ (metric m *ᵥ y) ≤ 1 ↔
      ((∀ j, v j = 0) ∧ (a = 0 ∨ a = 1 ∨ a = -1)) ∨ SimultaneousGraph.Branch a v := by
  dsimp only
  rw [form, div_le_iff₀ (by positivity), one_mul, ← SimultaneousGraph.short_four_five hm]
  unfold SimultaneousGraph.energy
  norm_cast

end
end GrossCrossings.Directional.SimultaneousMatrix
