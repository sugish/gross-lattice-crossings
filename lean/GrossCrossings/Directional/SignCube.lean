import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Linear forms on the sign cube

A linear form taking values in {-1,1} on more than 3/4 of the cube must
be a signed coordinate. Above 5/8 the only additional possibility is a
signed sum of three distinct coordinates. Both thresholds are strict.

We average over one coordinate at a time. Two and four free coordinates
give the upper bounds 3/4 and 10/16. No independence of the rows of a
sign matrix is assumed.

The final theorem also excludes two distinct extra rows at density
above 5/8 when signs and repeated rows are identified. A rank deficit
then comes from exactly one signed four-row relation.
-/

namespace GrossCrossings.Directional.SignCube

open Finset
noncomputable section

variable {ι : Type*}

def sign (b : Bool) : ℝ := if b then 1 else -1

def point (x : ι → Bool) (i : ι) : ℝ := sign (x i)

/-- A real number is a sign. -/
def IsSign (t : ℝ) : Prop := t = 1 ∨ t = -1

private def walk : ℕ → ℝ → ℕ
  | 0, t => if t = 1 ∨ t = -1 then 1 else 0
  | n+1, t => walk n (t+1) + walk n (t-1)

private theorem step_zero_le (t : ℝ) : walk 0 t ≤ 1 := by
  rw [walk]
  split <;> omega

private theorem one_le_two (t : ℝ) : walk 1 t ≤ 2 := by
  rw [walk]
  have := step_zero_le (t+1)
  have := step_zero_le (t-1)
  omega

private theorem one_off_zero {t : ℝ} (h : t ≠ 0) : walk 1 t ≤ 1 := by
  simp only [walk]
  split_ifs with ha hb
  · exfalso
    apply h
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> linarith
  all_goals omega

private theorem two_le_three (t : ℝ) : walk 2 t ≤ 3 := by
  rw [walk]
  by_cases h : t + 1 = 0
  · exact Nat.add_le_add (one_le_two _) (one_off_zero (by linarith : t-1 ≠ 0))
  · exact (Nat.add_le_add (one_off_zero h) (one_le_two _)).trans (by decide)

private theorem two_off_sign {t : ℝ} (h : ¬ IsSign t) : walk 2 t ≤ 1 := by
  have h₁ : t + 1 - 1 = t := by linarith
  have h₂ : t - 1 + 1 = t := by linarith
  unfold IsSign at h
  simp only [walk, h₁, h₂, if_neg h, zero_add, add_zero]
  split_ifs with ha hb
  · exfalso
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> linarith
  all_goals omega

private theorem three_le_six (t : ℝ) : walk 3 t ≤ 6 := by
  rw [walk]
  exact Nat.add_le_add (two_le_three _) (two_le_three _)

private theorem three_off_zero {t : ℝ} (h : t ≠ 0) : walk 3 t ≤ 4 := by
  rw [walk]
  by_cases ht : IsSign (t+1)
  · have hu : ¬ IsSign (t-1) := by
      intro hu
      apply h
      rcases ht with ht|ht <;> rcases hu with hu|hu <;> linarith
    exact Nat.add_le_add (two_le_three _) (two_off_sign hu)
  · exact (Nat.add_le_add (two_off_sign ht) (two_le_three _)).trans (by decide)

private theorem four_le_ten (t : ℝ) : walk 4 t ≤ 10 := by
  rw [walk]
  by_cases h : t + 1 = 0
  · exact Nat.add_le_add (three_le_six _) (three_off_zero (by linarith : t-1 ≠ 0))
  · exact (Nat.add_le_add (three_off_zero h) (three_le_six _)).trans (by decide)

private theorem pair_off_sign {a : ℝ} (ha : a ≠ 0) (hu : ¬ IsSign a) (t : ℝ) :
    walk 0 (t+a) + walk 0 (t-a) ≤ 1 := by
  simp only [walk]
  split_ifs with h₁ h₂
  · exfalso
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
    · exact ha (by linarith)
    · exact hu (Or.inl (by linarith))
    · exact hu (Or.inr (by linarith))
    · exact ha (by linarith)
  all_goals omega

variable [DecidableEq ι]

private def toggle (i : ι) (x : ι → Bool) (j : ι) : Bool :=
  if j = i then !(x j) else x j

private theorem toggle_twice (i : ι) (x : ι → Bool) :
    toggle i (toggle i x) = x := by
  funext j
  by_cases h : j = i <;> simp [toggle, h]

private def swapSign (i : ι) : Equiv.Perm (ι → Bool) :=
  ⟨toggle i, toggle i, toggle_twice i, toggle_twice i⟩

variable [Fintype ι]

private def total (a : ι → ℝ) (A : Finset ι) (x : ι → Bool) : ℝ :=
  ∑ i ∈ A, a i * sign (x i)

/-- Pair every vertex with its reflection in coordinate `i`. -/
private theorem pairing (a : ι → ℝ) (g : ℝ → ℕ) {A : Finset ι} {i : ι} (hi : i ∈ A) :
    2 * (∑ x, g (total a A x)) =
      ∑ x, (g (total a (A.erase i) x + a i) + g (total a (A.erase i) x - a i)) := by
  rw [two_mul]
  conv_lhs =>
    lhs
    rw [← Equiv.sum_comp (swapSign i) (fun x => g (total a A x))]
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x _
  change g (total a A (toggle i x)) + g (total a A x) = _
  have inv : total a (A.erase i) (toggle i x) = total a (A.erase i) x := by
    refine sum_congr rfl ?_
    intro j hj
    rw [toggle, if_neg (mem_erase.mp hj).1]
  have dec (y : ι → Bool) :
      total a A y = total a (A.erase i) y + a i * sign (y i) :=
    (sum_erase_add A (fun j => a j * sign (y j)) hi).symm
  rw [dec (toggle i x), inv, dec x]
  cases hx : x i <;> simp [toggle, hx, sign, sub_eq_add_neg, add_comm]

/-- Coefficients that enter a real linear form. -/
def support (a : ι → ℝ) : Finset ι := univ.filter fun i => a i ≠ 0

/-- The successful vertices for the coefficient vector `a`. -/
def hits (a : ι → ℝ) : Finset (ι → Bool) :=
  univ.filter fun x => (∑ i, a i * point x i) = 1 ∨ (∑ i, a i * point x i) = -1

@[simp] theorem mem_hits {a : ι → ℝ} {x : ι → Bool} :
    x ∈ hits a ↔ IsSign (∑ i, a i * point x i) := by
  simp [hits, IsSign]

omit [DecidableEq ι] in
private theorem dot_support (a v : ι → ℝ) :
    ∑ i ∈ support a, a i * v i = ∑ i, a i * v i := by
  refine sum_subset (subset_univ _) ?_
  intro i _ h
  simp [support] at h
  rw [h, zero_mul]

omit [DecidableEq ι] in
private theorem total_support (a : ι → ℝ) (x : ι → Bool) :
    total a (support a) x = ∑ i, a i * point x i := dot_support a (point x)

private theorem count_hits (a : ι → ℝ) :
    (hits a).card = ∑ x, walk 0 (total a (support a) x) := by
  simp only [walk, total_support, sum_boole, Nat.cast_id, hits]

private theorem sum_constant (k : ℕ) :
    (∑ _x : ι → Bool, k) = 2 ^ Fintype.card ι * k := by
  simp

/-- Above density one half, any nonzero coefficient has modulus one. -/
theorem coeff_of_half {a : ι → ℝ} (h : 2 ^ Fintype.card ι < 2 * (hits a).card)
    {i : ι} (hi : i ∈ support a) : IsSign (a i) := by
  by_contra hu
  apply h.not_ge
  rw [count_hits, pairing a (walk 0) hi]
  have hb := (mem_filter.mp hi).2
  calc
    _ ≤ ∑ _x : ι → Bool, 1 := sum_le_sum (fun x _ => pair_off_sign hb hu _)
    _ = 2 ^ Fintype.card ι := by simp

/-- Free `J` coordinates and count over their sign assignments first. -/
private theorem average {a : ι → ℝ} (hs : ∀ i ∈ support a, IsSign (a i)) (J : Finset ι)
    (hJ : J ⊆ support a) :
    2 ^ J.card * (hits a).card = ∑ x, walk J.card (total a (support a \ J) x) := by
  induction J using Finset.induction_on with
  | empty => simp [count_hits]
  | @insert i J hi ih =>
    have hi' := hJ (mem_insert_self i J)
    have hA : i ∈ support a \ J := mem_sdiff.mpr ⟨hi', hi⟩
    rw [card_insert_of_notMem hi, pow_succ', mul_assoc,
      ih (subset_insert i J |>.trans hJ), pairing a (walk J.card) hA, sdiff_insert]
    refine sum_congr rfl ?_
    intro x _
    rcases hs i hi' with h|h
    · rw [h, walk]
    · rw [h, walk, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]

private theorem weight_bound {a : ι → ℝ} (hs : ∀ i ∈ support a, IsSign (a i)) {k m : ℕ}
    (hk : k ≤ (support a).card) (hm : ∀ x, walk k x ≤ m) :
    2 ^ k * (hits a).card ≤ 2 ^ Fintype.card ι * m := by
  obtain ⟨J, hJ, hj⟩ := le_card_iff_exists_subset_card.mp hk
  have h := average hs J hJ
  rw [hj] at h
  rw [h, ← sum_constant (ι := ι) m]
  exact sum_le_sum (fun _ _ => hm _)

private theorem exact_weight {a : ι → ℝ} (hs : ∀ i ∈ support a, IsSign (a i)) :
    2 ^ (support a).card * (hits a).card =
      2 ^ Fintype.card ι * walk (support a).card 0 := by
  rw [average hs _ (Subset.refl _), ← sum_constant (ι := ι) _]
  simp [total]

/-- The first two nontrivial levels realize the constants exactly. -/
theorem sharp_three_quarters {a : ι → ℝ} (hs : ∀ i ∈ support a, IsSign (a i))
    (hc : (support a).card = 3) : 4 * (hits a).card = 3 * 2 ^ Fintype.card ι := by
  have h := exact_weight hs
  rw [hc, show walk 3 0 = 6 by norm_num [walk]] at h
  norm_num at h
  omega

theorem sharp_five_eighths {a : ι → ℝ} (hs : ∀ i ∈ support a, IsSign (a i))
    (hc : (support a).card = 5) : 8 * (hits a).card = 5 * 2 ^ Fintype.card ι := by
  have h := exact_weight hs
  rw [hc, show walk 5 0 = 20 by norm_num [walk]] at h
  norm_num at h
  omega

/-- Strictly more than five eighths forces support of size one or three.
Both the signs and the support are properties of the original coefficients. -/
theorem classify_five_eighths {a : ι → ℝ}
    (h : 5 * 2 ^ Fintype.card ι < 8 * (hits a).card) :
    (∀ i ∈ support a, IsSign (a i)) ∧ ((support a).card = 1 ∨ (support a).card = 3) := by
  have hs : ∀ i ∈ support a, IsSign (a i) := fun _ hi => coeff_of_half (by omega) hi
  refine ⟨hs, ?_⟩
  have lt : (support a).card < 4 := by
    by_contra! hk
    have h' := weight_bound hs hk four_le_ten
    norm_num at h'
    omega
  have he := exact_weight hs
  rcases (show (support a).card = 0 ∨ (support a).card = 1 ∨
      (support a).card = 2 ∨ (support a).card = 3 by omega) with h₀|h₁|h₂|h₃
  · rw [h₀, show walk 0 0 = 0 by norm_num [walk], mul_zero, pow_zero, one_mul] at he
    omega
  · exact Or.inl h₁
  · rw [h₂, show walk 2 0 = 0 by norm_num [walk], mul_zero] at he
    change 4 * (hits a).card = 0 at he
    omega
  · exact Or.inr h₃

/-- Strictly more than three quarters forces a signed coordinate. -/
theorem classify_three_quarters {a : ι → ℝ}
    (h : 3 * 2 ^ Fintype.card ι < 4 * (hits a).card) :
    (∀ i ∈ support a, IsSign (a i)) ∧ (support a).card = 1 := by
  obtain ⟨hs, hp|hp⟩ := classify_five_eighths (a := a) (by omega)
  · exact ⟨hs, hp⟩
  · exact False.elim (h.ne (sharp_three_quarters hs hp).symm)

/-- Coefficients with respect to the ordinary coordinate basis. -/
def coeff (L : (ι → ℝ) →ₗ[ℝ] ℝ) (i : ι) : ℝ := L (Pi.basisFun ℝ ι i)

omit [DecidableEq ι] in
theorem eval (L : (ι → ℝ) →ₗ[ℝ] ℝ) (v : ι → ℝ) :
    L v = ∑ i ∈ support (coeff L), coeff L i * v i := by
  rw [dot_support]
  have h := congrArg L ((Pi.basisFun ℝ ι).sum_repr v)
  simp only [map_sum, Pi.basisFun_repr, map_smul, smul_eq_mul] at h
  exact h.symm.trans (sum_congr rfl (fun i _ => mul_comm _ _))

@[simp] theorem mem_linear_hits {L : (ι → ℝ) →ₗ[ℝ] ℝ} {x : ι → Bool} :
    x ∈ hits (coeff L) ↔ IsSign (L (point x)) := by
  rw [mem_hits, eval L, dot_support]

/-- A signed coordinate on the whole real vector space. -/
def Coordinate (L : (ι → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∃ i : ι, ∃ a : ℝ, IsSign a ∧ ∀ v, L v = a * v i

/-- A signed sum of exactly three distinct coordinates. -/
def Triple (L : (ι → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∃ i j k : ι, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ∃ a b c : ℝ, IsSign a ∧ IsSign b ∧ IsSign c ∧
      ∀ v, L v = a * v i + b * v j + c * v k

omit [DecidableEq ι] in
private theorem coordinate_one {L : (ι → ℝ) →ₗ[ℝ] ℝ}
    (hs : ∀ i ∈ support (coeff L), IsSign (coeff L i)) (hc : (support (coeff L)).card = 1) :
    Coordinate L := by
  obtain ⟨i, hi⟩ := card_eq_one.mp hc
  refine ⟨i, coeff L i, hs i (by simp [hi]), fun v => ?_⟩
  rw [eval, hi, sum_singleton]

theorem linear_three_quarters {L : (ι → ℝ) →ₗ[ℝ] ℝ}
    (h : 3 * 2 ^ Fintype.card ι < 4 * (hits (coeff L)).card) : Coordinate L := by
  exact (classify_three_quarters h).elim coordinate_one

theorem linear_five_eighths {L : (ι → ℝ) →ₗ[ℝ] ℝ}
    (h : 5 * 2 ^ Fintype.card ι < 8 * (hits (coeff L)).card) : Coordinate L ∨ Triple L := by
  obtain ⟨hs, hp|hp⟩ := classify_five_eighths h
  · exact Or.inl (coordinate_one hs hp)
  obtain ⟨i, j, k, hij, hik, hjk, hS⟩ := card_eq_three.mp hp
  refine Or.inr ⟨i, j, k, hij, hik, hjk, coeff L i, coeff L j, coeff L k,
    hs i (by simp [hS]), hs j (by simp [hS]), hs k (by simp [hS]), fun v => ?_⟩
  rw [eval, hS]
  simp [hij, hik, hjk, add_assoc]

/-- Includes the empty set of coordinates, when the premise is impossible. -/
theorem linear_all {L : (ι → ℝ) →ₗ[ℝ] ℝ} (h : ∀ x, IsSign (L (point x))) :
    Coordinate L := by
  have he : hits (coeff L) = univ := eq_univ_of_forall (fun x => mem_linear_hits.mpr (h x))
  apply linear_three_quarters
  rw [he, card_univ, Fintype.card_fun, Fintype.card_bool]
  have : 0 < 2 ^ Fintype.card ι := Nat.pow_pos (by decide)
  omega

/-- All sign columns satisfying the four-row parallelogram relation. -/
def parallelograms : Finset (Fin 4 → Bool) :=
  univ.filter fun x => sign (x 0) + sign (x 1) = sign (x 2) + sign (x 3)

/-- Forgetting the first sign identifies these columns with the successful
vertices for the form `-x₀+x₁+x₂`. The first sign is uniquely recovered. -/
theorem parallelogram_count : parallelograms.card = 6 := by
  let a : Fin 3 → ℝ := fun i => if i = 0 then -1 else 1
  have hs : ∀ i ∈ support a, IsSign (a i) := by
    intro i _
    unfold IsSign
    dsimp [a]
    split <;> simp
  have hsu : support a = univ := by
    apply eq_univ_of_forall
    intro i
    simp only [support, mem_filter, mem_univ, true_and, a]
    split <;> norm_num
  have h₃ := sharp_three_quarters hs (by rw [hsu, card_univ, Fintype.card_fin])
  rw [Fintype.card_fin] at h₃
  have hp (x : Fin 4 → Bool) : x ∈ parallelograms ↔
      sign (x 0) + sign (x 1) = sign (x 2) + sign (x 3) := by
    simp [parallelograms]
  have he (x : Fin 3 → Bool) : x ∈ hits a ↔
      IsSign (-sign (x 0) + sign (x 1) + sign (x 2)) := by
    rw [mem_hits, Fin.sum_univ_three]
    simp [a, point, show (2 : Fin 3) ≠ 0 by decide]
  have drop (x : Fin 4 → Bool) (hx : x ∈ parallelograms) :
      -sign (x 1) + sign (x 2) + sign (x 3) = sign (x 0) := by
    linarith only [(hp x).mp hx]
  suffices h : parallelograms.card = (hits a).card by omega
  refine card_bij (fun x _ (j : Fin 3) => x j.succ) ?_ ?_ ?_
  · intro x hx
    rw [he]
    change IsSign (-sign (x 1) + sign (x 2) + sign (x 3))
    rw [drop x hx]
    cases x 0 <;> simp [IsSign, sign]
  · intro x hx y hy hxy
    have h₁ : x 1 = y 1 := congrFun hxy 0
    have h₂ : x 2 = y 2 := congrFun hxy 1
    have h₃' : x 3 = y 3 := congrFun hxy 2
    funext i
    refine Fin.cases ?_ (fun j => congrFun hxy j) i
    have h : sign (x 0) = sign (y 0) := by
      rw [← drop x hx, ← drop y hy, h₁, h₂, h₃']
    cases hx' : x 0 <;> cases hy' : y 0 <;> first | rfl | norm_num [hx', hy', sign] at h
  · intro x hx
    obtain ⟨b, hb⟩ : ∃ b : Bool, sign b = -sign (x 0) + sign (x 1) + sign (x 2) := by
      rcases (he x).mp hx with h|h
      · exact ⟨true, h.symm⟩
      · exact ⟨false, h.symm⟩
    refine ⟨Fin.cons b x, ?_, rfl⟩
    rw [hp]
    change sign b + sign (x 0) = sign (x 1) + sign (x 2)
    linarith only [hb]

open Module

/-- A set of independent coordinate restrictions on a real subspace.
Its cardinality is the actual rank of the subspace. -/
structure Chart (W : Submodule ℝ (ι → ℝ)) where
  axis : Fin (finrank ℝ W) ↪ ι
  equiv : W ≃ₗ[ℝ] (Fin (finrank ℝ W) → ℝ)
  project : ∀ w i, equiv w i = w.val (axis i)

omit [DecidableEq ι] in
theorem chart_exists (W : Submodule ℝ (ι → ℝ)) : Nonempty (Chart W) := by
  let P : ι → Dual ℝ W := fun i => (LinearMap.proj i).comp W.subtype
  have top : Submodule.span ℝ (Set.range P) = ⊤ := by
    refine Submodule.span_eq_top_of_ne_zero ?_
    intro w hw
    by_contra none
    apply hw
    apply Subtype.ext
    funext i
    exact Classical.byContradiction (fun hi => none ⟨P i, ⟨i, rfl⟩, hi⟩)
  obtain ⟨κ, a, ha, h, hi⟩ := exists_linearIndependent' ℝ P
  let : Fintype κ := Fintype.ofInjective a ha
  let b : Basis κ ℝ (Dual ℝ W) := Basis.mk hi (h.trans top).ge
  let e : κ ≃ Fin (finrank ℝ W) :=
    Fintype.equivFinOfCardEq ((finrank_eq_card_basis b).symm.trans Subspace.dual_finrank_eq)
  refine ⟨⟨⟨a ∘ e.symm, ha.comp e.symm.injective⟩,
    (evalEquiv ℝ W).trans (b.reindex e).dualBasis.equivFun, ?_⟩⟩
  intro w i
  rw [LinearEquiv.trans_apply, Basis.equivFun_apply, Basis.dualBasis_repr,
    Basis.reindex_apply]
  change (evalEquiv ℝ W w) (Basis.mk hi (h.trans top).ge (e.symm i)) = _
  rw [Basis.mk_apply]
  rfl

/-- Boolean encoding keeps opposite sign columns distinct. -/
def vertices (W : Submodule ℝ (ι → ℝ)) : Finset (ι → Bool) := by
  classical
  exact univ.filter fun x => point x ∈ W

@[simp] theorem mem_vertices {W : Submodule ℝ (ι → ℝ)} {x : ι → Bool} :
    x ∈ vertices W ↔ point x ∈ W := by
  classical
  simp [vertices]

private theorem sign_injective : Function.Injective sign := by
  intro x y h
  cases x <;> cases y <;> first | rfl | norm_num [sign] at h

private theorem sign_isSign (b : Bool) : IsSign (sign b) := by
  cases b <;> simp [sign, IsSign]

variable {W : Submodule ℝ (ι → ℝ)}

omit [DecidableEq ι] [Fintype ι] in
def Chart.form (C : Chart W) (i : ι) : (Fin (finrank ℝ W) → ℝ) →ₗ[ℝ] ℝ :=
  ((LinearMap.proj i).comp W.subtype).comp C.equiv.symm.toLinearMap

omit [DecidableEq ι] [Fintype ι] in
theorem Chart.recover (C : Chart W) (i : ι) (w : W) : C.form i (C.equiv w) = w.val i := by
  change (C.equiv.symm (C.equiv w)).val i = _
  rw [LinearEquiv.symm_apply_apply]

private theorem Chart.restrict_point (C : Chart W) {x : ι → Bool} (hx : x ∈ vertices W) :
    point (x ∘ C.axis) = C.equiv ⟨point x, mem_vertices.mp hx⟩ := by
  funext i
  rw [C.project]
  rfl

private theorem Chart.inj (C : Chart W) :
    Set.InjOn (fun x : ι → Bool => x ∘ C.axis) ↑(vertices W) := by
  intro x hx y hy he
  have h : C.equiv ⟨point x, mem_vertices.mp hx⟩ = C.equiv ⟨point y, mem_vertices.mp hy⟩ := by
    rw [← C.restrict_point hx, ← C.restrict_point hy]
    exact congrArg point he
  funext i
  exact sign_injective (congrFun (congrArg Subtype.val (C.equiv.injective h)) i)

/-- The sign cube cuts a rank-`j` subspace in at most `2^j` vertices. -/
theorem vertices_bound (W : Submodule ℝ (ι → ℝ)) :
    (vertices W).card ≤ 2 ^ finrank ℝ W := by
  obtain ⟨C⟩ := chart_exists W
  have h := card_le_card_of_injOn (fun x : ι → Bool => x ∘ C.axis)
    (fun _ _ => mem_univ _) C.inj
  simpa using h

theorem Chart.card_le_hits (C : Chart W) (i : ι) :
    (vertices W).card ≤ (hits (coeff (C.form i))).card := by
  refine card_le_card_of_injOn (fun x : ι → Bool => x ∘ C.axis) ?_ C.inj
  intro x hx
  change x ∘ C.axis ∈ hits (coeff (C.form i))
  rw [mem_linear_hits, C.restrict_point hx, C.recover]
  exact sign_isSign _

/-- Two distinct rows agree up to a sign throughout the subspace. -/
def Repeats (W : Submodule ℝ (ι → ℝ)) : Prop :=
  ∃ i j : ι, i ≠ j ∧ ∃ a : ℝ, IsSign a ∧ ∀ w : W, w.val i = a * w.val j

/-- A genuine signed four-term relation, with all four rows distinct. -/
def FourRows (W : Submodule ℝ (ι → ℝ)) : Prop :=
  ∃ u i j k : ι, u ≠ i ∧ u ≠ j ∧ u ≠ k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ∃ a b c : ℝ, IsSign a ∧ IsSign b ∧ IsSign c ∧
      ∀ w : W, w.val u = a * w.val i + b * w.val j + c * w.val k

omit [DecidableEq ι] in
private theorem Chart.extra (C : Chart W) (h : finrank ℝ W < Fintype.card ι) :
    ∃ i : ι, ∀ j, i ≠ C.axis j := by
  by_contra! h'
  have hsurj : Function.Surjective C.axis := fun i =>
    (h' i).imp (fun _ hj => hj.symm)
  have := Fintype.card_le_of_surjective C.axis hsurj
  rw [Fintype.card_fin] at this
  omega

omit [DecidableEq ι] [Fintype ι] in
private theorem Chart.repeats (C : Chart W) {i : ι} (hi : ∀ j, i ≠ C.axis j)
    (h : Coordinate (C.form i)) : Repeats W := by
  obtain ⟨j, a, ha, he⟩ := h
  refine ⟨i, C.axis j, hi j, a, ha, fun w => ?_⟩
  have h' := he (C.equiv w)
  rw [C.recover, C.project] at h'
  exact h'

/-- For a rank-deficient subspace, density above three quarters in its
independent coordinates forces two rows to agree up to sign. -/
theorem repeats_of_dense (hr : finrank ℝ W < Fintype.card ι)
    (h : 3 * 2 ^ finrank ℝ W < 4 * (vertices W).card) : Repeats W := by
  obtain ⟨C⟩ := chart_exists W
  obtain ⟨i, hi⟩ := C.extra hr
  apply C.repeats hi
  apply linear_three_quarters
  rw [Fintype.card_fin]
  have := C.card_le_hits i
  omega

/-- With repeated and opposite rows excluded, more than five eighths of
the rank bound implies a relation among four distinct rows. -/
theorem four_rows_of_dense (hr : finrank ℝ W < Fintype.card ι)
    (h : 5 * 2 ^ finrank ℝ W < 8 * (vertices W).card) (hne : ¬ Repeats W) :
    FourRows W := by
  obtain ⟨C⟩ := chart_exists W
  obtain ⟨u, hu⟩ := C.extra hr
  have hl : 5 * 2 ^ Fintype.card (Fin (finrank ℝ W)) <
      8 * (hits (coeff (C.form u))).card := by
    rw [Fintype.card_fin]
    have := C.card_le_hits u
    omega
  rcases linear_five_eighths hl with hc|ht
  · exact (hne (C.repeats hu hc)).elim
  obtain ⟨i, j, k, hij, hik, hjk, a, b, c, ha, hb, hc, he⟩ := ht
  refine ⟨u, C.axis i, C.axis j, C.axis k, hu i, hu j, hu k,
    C.axis.injective.ne hij, C.axis.injective.ne hik, C.axis.injective.ne hjk,
    a, b, c, ha, hb, hc, fun w => ?_⟩
  have h' := he (C.equiv w)
  rw [C.recover, C.project, C.project, C.project] at h'
  exact h'

private theorem IsSign.mul {x y : ℝ} (hx : IsSign x) (hy : IsSign y) : IsSign (x*y) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [IsSign]

private theorem IsSign.ne_zero {x : ℝ} (hx : IsSign x) : x ≠ 0 := by
  rcases hx with rfl|rfl <;> simp

private theorem IsSign.self {x : ℝ} (hx : IsSign x) : x*x = 1 := by
  rcases hx with rfl|rfl <;> simp

private theorem same_sign {a b c : ℝ} (ha : IsSign a) (hb : IsSign b) (hc : IsSign c)
    (hne : ¬ IsSign (a + b + c)) : b = a ∧ c = a := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    first | exact ⟨rfl, rfl⟩ | norm_num [IsSign] at hne

private theorem failed_triple {a : ι → ℝ} (hs : ∀ i ∈ support a, IsSign (a i))
    (hc : (support a).card = 3) {x : ι → Bool} (hx : x ∉ hits a) :
    ∃ t : ℝ, IsSign t ∧ ∀ i ∈ support a, a i * sign (x i) = t := by
  obtain ⟨i, j, k, hij, hik, hjk, he⟩ := card_eq_three.mp hc
  have good l (hl : l ∈ support a) : IsSign (a l * sign (x l)) :=
    (hs l hl).mul (sign_isSign _)
  have hi := good i (by simp [he])
  have hj := good j (by simp [he])
  have hk := good k (by simp [he])
  rw [mem_hits, ← dot_support, he] at hx
  simp only [sum_insert (by simp [hij, hik] : i ∉ ({j,k} : Finset ι)),
    sum_insert (by simp [hjk] : j ∉ ({k} : Finset ι)), sum_singleton,
    ← add_assoc, point] at hx
  obtain ⟨h₁, h₂⟩ := same_sign hi hj hk hx
  refine ⟨_, hi, ?_⟩
  intro l hl
  simp only [he, mem_insert, mem_singleton] at hl
  rcases hl with rfl|rfl|rfl
  · rfl
  · exact h₁
  · exact h₂

private theorem recover_flip {a : ι → ℝ} (hs : ∀ i ∈ support a, IsSign (a i))
    (hc : (support a).card = 3) {i : ι} (hi : i ∈ support a)
    {x : ι → Bool} (hx : x ∉ hits a) : toggle i x ∈ hits a := by
  by_contra hn
  obtain ⟨c, hs₁, h₁⟩ := failed_triple hs hc hx
  obtain ⟨d, _, h₂⟩ := failed_triple hs hc hn
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < ((support a).erase i).card by
    rw [card_erase_of_mem hi, hc]; decide)
  obtain ⟨hji, hja⟩ := mem_erase.mp hj
  have he := h₂ j hja
  rw [toggle, if_neg hji, h₁ j hja] at he
  have hm := h₂ i hi
  have hn' : sign (toggle i x i) = -sign (x i) := by
    cases h : x i <;> simp [toggle, h, sign]
  rw [hn', mul_neg, h₁ i hi] at hm
  exact hs₁.ne_zero (by linarith)

private theorem preserve_flip {a : ι → ℝ} {i : ι} (hi : i ∉ support a)
    {x : ι → Bool} (hx : x ∉ hits a) : toggle i x ∉ hits a := by
  have he : total a (support a) (toggle i x) = total a (support a) x := by
    refine sum_congr rfl (fun j hj => ?_)
    rw [toggle, if_neg (by rintro rfl; contradiction : j ≠ i)]
  rw [mem_hits, ← total_support, he, total_support]
  exact fun h => hx (mem_hits.mpr h)

/-- Two signed triple sums with a common successful set larger than
five eighths differ by at most an overall sign. -/
theorem triple_rigidity {a b : ι → ℝ} (ha : ∀ i ∈ support a, IsSign (a i))
    (hb : ∀ i ∈ support b, IsSign (b i)) (hca : (support a).card = 3)
    (hcb : (support b).card = 3)
    (hd : 5 * 2 ^ Fintype.card ι < 8 * (hits a ∩ hits b).card) :
    ∃ e : ℝ, IsSign e ∧ ∀ i, a i = e * b i := by
  let T := (hits a ∪ hits b)ᶜ
  have large : (hits a)ᶜ.card < 2 * T.card := by
    have := sharp_three_quarters ha hca
    have := sharp_three_quarters hb hcb
    have := card_union_add_card_inter (hits a) (hits b)
    unfold T
    rw [card_compl, card_compl, Fintype.card_fun, Fintype.card_bool]
    omega
  have bad {x : ι → Bool} (hx : x ∈ T) : x ∉ hits a ∧ x ∉ hits b := by
    simpa [T] using hx
  have same : support b = support a := by
    apply eq_of_subset_of_card_le _ (by omega)
    intro i hi
    by_contra hni
    have h₁ : T ∪ T.image (toggle i) ⊆ (hits a)ᶜ := by
      intro x hx
      rw [mem_compl]
      rcases mem_union.mp hx with hx|hx
      · exact (bad hx).1
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact preserve_flip hni (bad hy).1
    have h₂ : Disjoint T (T.image (toggle i)) := by
      apply disjoint_left.mpr
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
      exact (bad hx).2 (recover_flip hb hcb hi (bad hy).2)
    have h₃ := card_le_card h₁
    have hinj : Function.Injective (toggle i) :=
      Function.LeftInverse.injective (show Function.LeftInverse (toggle i) (toggle i)
        from toggle_twice i)
    rw [card_union_of_disjoint h₂, card_image_of_injective _ hinj] at h₃
    omega
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨t, ht, h₁⟩ := failed_triple ha hca (bad hx).1
  obtain ⟨u, hu, h₂⟩ := failed_triple hb hcb (bad hx).2
  refine ⟨t*u, ht.mul hu, fun i => ?_⟩
  by_cases hi : i ∈ support b
  · apply mul_right_cancel₀ (sign_isSign (x i)).ne_zero
    rw [h₁ i (same ▸ hi), mul_assoc, h₂ i hi, mul_assoc, hu.self, mul_one]
  · have hi' : i ∉ support a := by rwa [← same]
    simp [support] at hi hi'
    rw [hi, hi', mul_zero]

/-- Every sign assignment for which all the extra rows pass their tests
gives a distinct cube vertex in the original subspace. -/
theorem Chart.extend (C : Chart W) {T : Finset (Fin (finrank ℝ W) → Bool)}
    (h : ∀ x ∈ T, ∀ i, (∀ j, i ≠ C.axis j) → IsSign (C.form i (point x))) :
    T.card ≤ (vertices W).card := by
  let w := fun x => C.equiv.symm (point x)
  let lift := fun x i => decide ((w x).val i = 1)
  have he (x) (hx : x ∈ T) : point (lift x) = (w x).val := by
    funext i
    have ho : IsSign ((w x).val i) := by
      by_cases hi : ∀ j, i ≠ C.axis j
      · exact h x hx i hi
      · push Not at hi
        obtain ⟨j, rfl⟩ := hi
        rw [← C.project, show C.equiv (w x) = point x from C.equiv.apply_symm_apply _]
        exact sign_isSign _
    rcases ho with ho|ho <;> norm_num [point, lift, sign, ho]
  apply card_le_card_of_injOn lift
  · intro x hx
    change lift x ∈ vertices W
    rw [mem_vertices, he x hx]
    exact (w x).property
  · intro x hx y hy hxy
    have hw : w x = w y := Subtype.ext (by rw [← he x hx, ← he y hy, hxy])
    have hxy' : point x = point y := C.equiv.symm.injective hw
    funext j
    exact sign_injective (congrFun hxy' j)

/-- Above three quarters there is no intermediate size. -/
theorem full_of_dense (h : 3 * 2 ^ finrank ℝ W < 4 * (vertices W).card) :
    (vertices W).card = 2 ^ finrank ℝ W := by
  obtain ⟨C⟩ := chart_exists W
  apply (vertices_bound W).antisymm
  have he : (univ : Finset (Fin (finrank ℝ W) → Bool)).card = 2 ^ finrank ℝ W := by simp
  rw [← he]
  apply C.extend
  intro x _ i _
  have hl : Coordinate (C.form i) := by
    apply linear_three_quarters
    rw [Fintype.card_fin]
    have := C.card_le_hits i
    omega
  obtain ⟨j, a, ha, hh⟩ := hl
  rw [hh]
  exact ha.mul (sign_isSign _)

private theorem Chart.extra_triple (C : Chart W) (h : 5 * 2 ^ finrank ℝ W < 8 * (vertices W).card)
    (hne : ¬ Repeats W) {u : ι} (hu : ∀ j, u ≠ C.axis j) :
    (∀ i ∈ support (coeff (C.form u)), IsSign (coeff (C.form u) i)) ∧
    (support (coeff (C.form u))).card = 3 := by
  have hl : 5 * 2 ^ Fintype.card (Fin (finrank ℝ W)) <
      8 * (hits (coeff (C.form u))).card := by
    rw [Fintype.card_fin]
    have := C.card_le_hits u
    omega
  obtain ⟨hs, hc|hc⟩ := classify_five_eighths hl
  · exact (hne (C.repeats hu (coordinate_one hs hc))).elim
  · exact ⟨hs, hc⟩

private theorem Chart.unique_extra (C : Chart W) (h : 5 * 2 ^ finrank ℝ W < 8 * (vertices W).card)
    (hne : ¬ Repeats W) {u v : ι} (hu : ∀ j, u ≠ C.axis j) (hv : ∀ j, v ≠ C.axis j) :
    u = v := by
  obtain ⟨ha, hca⟩ := C.extra_triple h hne hu
  obtain ⟨hb, hcb⟩ := C.extra_triple h hne hv
  have h₁ : (vertices W).card ≤ (hits (coeff (C.form u)) ∩ hits (coeff (C.form v))).card := by
    refine card_le_card_of_injOn (fun x : ι → Bool => x ∘ C.axis) ?_ C.inj
    intro x hx
    apply mem_inter.mpr
    constructor <;> rw [mem_linear_hits, C.restrict_point hx, C.recover] <;> exact sign_isSign _
  obtain ⟨e, he, hcoeff⟩ := triple_rigidity ha hb hca hcb (by rw [Fintype.card_fin]; omega)
  by_contra hne'
  apply hne
  refine ⟨u, v, hne', e, he, fun w => ?_⟩
  rw [← C.recover u w, ← C.recover v w, eval, eval (C.form v), dot_support,
    dot_support, mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [hcoeff i, mul_assoc]

/-- The only rank-deficient case above density five eighths with no two
rows agreeing up to sign is a single four-row relation. The subspace
has codimension one and attains exactly three quarters of its rank bound. -/
theorem sharp_rank_gap (hr : finrank ℝ W < Fintype.card ι)
    (h : 5 * 2 ^ finrank ℝ W < 8 * (vertices W).card) (hne : ¬ Repeats W) :
    Fintype.card ι = finrank ℝ W + 1 ∧
    4 * (vertices W).card = 3 * 2 ^ finrank ℝ W ∧ FourRows W := by
  obtain ⟨C⟩ := chart_exists W
  obtain ⟨u, hu⟩ := C.extra hr
  have unique (v : ι) (hv : ∀ j, v ≠ C.axis j) : v = u := C.unique_extra h hne hv hu
  refine ⟨?_, ?_, four_rows_of_dense hr h hne⟩
  · let f : Option (Fin (finrank ℝ W)) → ι := fun o => o.elim u C.axis
    have surj : Function.Surjective f := by
      intro i
      by_cases hi : ∀ j, i ≠ C.axis j
      · exact ⟨none, (unique i hi).symm⟩
      push Not at hi
      obtain ⟨j, rfl⟩ := hi
      exact ⟨some j, rfl⟩
    have he := Fintype.card_le_of_surjective f surj
    rw [Fintype.card_option, Fintype.card_fin] at he
    omega
  · have he : (vertices W).card = (hits (coeff (C.form u))).card := by
      apply (C.card_le_hits u).antisymm
      apply C.extend
      intro x hx i hi
      rw [unique i hi]
      exact mem_linear_hits.mp hx
    obtain ⟨hs, hc⟩ := C.extra_triple h hne hu
    rw [he, sharp_three_quarters hs hc, Fintype.card_fin]

end
end GrossCrossings.Directional.SignCube
