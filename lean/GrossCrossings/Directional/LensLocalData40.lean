import GrossCrossings.Directional.LensLocalPath40

/-! Local inputs for the truncated product. A slot has no prescribed value
outside its own sublevel. One input can vary through a relative homotopy
without requiring the other inputs to lose one dimension of support. -/

noncomputable section

namespace GrossCrossings.Directional

open LensSphere31 LensNormalize39 LensLocalSmash40 LensPaste40 LensLocalPath40

variable {X : Type*} {t n : ℕ}

namespace LensLocalData40

/-- Each slot has its own domain. -/
abbrev Local (dim : Fin t → X → ℕ) (m n : ℕ) :=
  ∀ i, {x : X // dim i x ≤ m} → E n × ℝ

def fill (dim : Fin t → X → ℕ) (m : ℕ) (s : Local dim m n) (i : Fin t) : X → E n × ℝ :=
  paste {x | dim i x ≤ m} (s i) (0,-1)

theorem fill_in (dim : Fin t → X → ℕ) (m : ℕ) (s : Local dim m n)
    (i : Fin t) (x : X) (h : dim i x ≤ m) : fill dim m s i x = s i ⟨x,h⟩ :=
  paste_in {x | dim i x ≤ m} (s i) (0,-1) x h

/-- Pointwise independence of the values chosen outside the local domains. -/
theorem prod_congr (dim : Fin t → X → ℕ) (m : ℕ) {f g : Fin t → X → E n × ℝ}
    (h : ∀ i x, dim i x ≤ m → f i x = g i x) : prod dim m f = prod dim m g := by
  funext x
  by_cases hx : ∀ i, dim i x ≤ m
  · rw [prod_in dim m f x hx,prod_in dim m g x hx]
    exact congrArg LensSmash40.smash (funext fun i => h i x (hx i))
  · rw [prod_out dim m f x hx,prod_out dim m g x hx]

theorem prod_eq_fill (dim : Fin t → X → ℕ) (m : ℕ) (s : Local dim m n)
    (f : Fin t → X → E n × ℝ) (h : ∀ i x (hx : dim i x ≤ m), f i x = s i ⟨x,hx⟩) :
    prod dim m f = prod dim m (fill dim m s) :=
  prod_congr dim m fun i x hx => (h i x hx).trans (fill_in dim m s i x hx).symm

def cylinder (dim : Fin t → X → ℕ) (i : Fin t) (z : X × unitInterval) := dim i z.1

/-- Insert the homotopy into slot j, leaving the other local inputs fixed. -/
def vary (dim : Fin t → X → ℕ) (m : ℕ) (s : Local dim m n) (j : Fin t)
    (u : {x : X // dim j x ≤ m} × unitInterval → E n × ℝ) :
    Local (cylinder dim) m n :=
  fun i z => if h : i = j then u (⟨z.val.1, by rw [← h]; exact z.property⟩, z.val.2)
    else s i ⟨z.val.1,z.property⟩

theorem vary_self (dim : Fin t → X → ℕ) (m : ℕ) (s : Local dim m n) (j : Fin t)
    (u : {x : X // dim j x ≤ m} × unitInterval → E n × ℝ)
    (z : {z // cylinder dim j z ≤ m}) :
    vary dim m s j u j z = u (⟨z.val.1,z.property⟩,z.val.2) := by simp [vary]

theorem vary_other (dim : Fin t → X → ℕ) (m : ℕ) (s : Local dim m n) (j : Fin t)
    (u : {x : X // dim j x ≤ m} × unitInterval → E n × ℝ)
    {i : Fin t} (hi : i ≠ j) (z : {z // cylinder dim i z ≤ m}) :
    vary dim m s j u i z = s i ⟨z.val.1,z.property⟩ := by simp [vary,hi]

/-- A time slice of a cylindrical product agrees with any tuple of
extensions of the local data at that time, in particular at either end. -/
theorem prod_slice (dim : Fin t → X → ℕ) (m : ℕ) (s : Local (cylinder dim) m n)
    (a : unitInterval) (g : Fin t → X → E n × ℝ)
    (h : ∀ i x (hx : dim i x ≤ m), s i ⟨(x,a),hx⟩ = g i x) (x : X) :
    prod (cylinder dim) m (fill (cylinder dim) m s) (x,a) = prod dim m g x := by
  by_cases hx : ∀ i, dim i x ≤ m
  · rw [prod_in _ _ _ _ (show ∀ i, cylinder dim i (x,a) ≤ m from hx), prod_in _ _ _ _ hx]
    exact congrArg LensSmash40.smash (funext fun i =>
      (fill_in _ _ s i (x,a) (hx i)).trans (h i x (hx i)))
  · rw [prod_out _ _ _ _ (show ¬∀ i, cylinder dim i (x,a) ≤ m from hx), prod_out _ _ _ _ hx]

/-- The single varying slot can start one dimension lower at fixed total cost. -/
theorem one_budget (dim : Fin t → X → ℕ) (d w : ℕ) (j : Fin t)
    (hb : ∀ x, ∑ i, dim i x ≤ t*d+w) (x : X) (k : Fin t) :
    (∑ i, dim i x) + (if k = j then d-1 else d) ≤
      d+w+1 + ∑ i : Fin t, if i = j then d-1 else d := by
  let cost (i : Fin t) := if i = j then d-1 else d
  have he : t*d ≤ (∑ i, cost i) + 1 := by
    have ht := Finset.sum_le_sum (s := Finset.univ)
      (f := fun _ : Fin t => d) (g := fun i => cost i + if i = j then 1 else 0)
      (fun i _ => by unfold cost; split <;> omega)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] using ht
  have hi : cost k ≤ d := by unfold cost; split <;> omega
  change (∑ i, dim i x) + cost k ≤ d+w+1 + ∑ i, cost i
  have := hb x
  omega

end LensLocalData40

open LensLocalData40

namespace LensLocalPath40.Conditions

variable [TopologicalSpace X]

/-- No continuous extension of an individual input is assumed. -/
theorem of_local (dim : Fin t → X → ℕ) (m : ℕ) (s : Local dim m n) (d : Fin t → ℕ)
    (hc : ∀ i k, IsClosed {x | dim i x ≤ k})
    (hb : ∀ x j, (∑ i, dim i x) + d j ≤ m + ∑ i, d i)
    (hf : ∀ i, Continuous (s i))
    (hu : ∀ i z, normSq (s i z) = 1)
    (hl : ∀ i z, dim i z.val < d i → s i z = (0,-1)) :
    Conditions dim m (fill dim m s) d := by
  refine ⟨hc,hb,?_,?_,?_⟩
  · intro i
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : {x | dim i x ≤ m}.domRestrict (fill dim m s i) = s i :=
      funext fun z => fill_in dim m s i z.val z.property
    rw [he]
    exact hf i
  · intro i x hx
    rw [fill_in _ _ _ _ _ hx]
    exact hu i _
  · intro i x hx
    by_cases h : dim i x ≤ m
    · rw [fill_in _ _ _ _ _ h]
      exact hl i _ hx
    · exact paste_out _ _ _ _ h

/-- The homotopy in slot j fixes the levels below d-1. All other
representatives stay fixed in time and are south below d. -/
theorem of_local_one (dim : Fin t → X → ℕ) (d w : ℕ) (s : Local dim (d+w+1) n)
    (j : Fin t) (u : {x : X // dim j x ≤ d+w+1} × unitInterval → E n × ℝ)
    (hc : ∀ i k, IsClosed {x | dim i x ≤ k})
    (hb : ∀ x, ∑ i, dim i x ≤ t*d+w)
    (hf : ∀ i, i ≠ j → Continuous (s i))
    (hu : ∀ i, i ≠ j → ∀ z, normSq (s i z) = 1)
    (hl : ∀ i, i ≠ j → ∀ z, dim i z.val < d → s i z = (0,-1))
    (hf' : Continuous u) (hu' : ∀ z, normSq (u z) = 1)
    (hl' : ∀ z, dim j z.1.val < d-1 → u z = (0,-1)) :
    Conditions (cylinder dim) (d+w+1) (fill _ _ (vary dim (d+w+1) s j u))
      (fun i => if i = j then d-1 else d) := by
  refine of_local _ _ _ _ (fun i k => (hc i k).preimage continuous_fst)
    (fun z => one_budget dim d w j hb z.1) ?_ ?_ ?_
  · intro i
    by_cases h : i = j
    · subst i
      have he : vary dim (d+w+1) s j u j =
          fun z => u (⟨z.val.1,z.property⟩,z.val.2) := funext (vary_self _ _ _ _ _)
      rw [he]
      exact hf'.comp ((continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd)
    · have he : vary dim (d+w+1) s j u i =
          fun z => s i ⟨z.val.1,z.property⟩ := funext (vary_other _ _ _ _ _ h)
      rw [he]
      exact (hf i h).comp (continuous_subtype_val.fst.subtype_mk _)
  · intro i z
    by_cases h : i = j
    · subst i
      rw [vary_self]
      exact hu' _
    · rw [vary_other _ _ _ _ _ h]
      exact hu i h _
  · intro i z hz
    by_cases h : i = j
    · subst i
      rw [vary_self]
      rw [if_pos rfl] at hz
      exact hl' _ hz
    · rw [vary_other _ _ _ _ _ h]
      rw [if_neg h] at hz
      exact hl i h _ hz

end LensLocalPath40.Conditions

#print axioms LensLocalPath40.Conditions.of_local
#print axioms LensLocalPath40.Conditions.of_local_one
#print axioms LensLocalData40.prod_congr
#print axioms LensLocalData40.prod_slice

end GrossCrossings.Directional
