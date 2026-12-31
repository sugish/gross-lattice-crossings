import GrossCrossings.Directional.LensNormalize39

/-! # Folding an orbit of sections about the south pole

An orbit sum counts group elements, including stabilizers. We use a
sparsity condition on those elements. For a free action the weaker-looking
condition on distinct points implies it. Time carries the trivial action.
-/

noncomputable section

namespace GrossCrossings.Directional.LensOrbitFold40

open LensSphere31 LensNormalize39

def e (n : ℕ) : E n × ℝ := (0,-1)

variable {n : ℕ} {X T : Type*} (G : Type*) [Group G] [MulAction G X]

/-- At most one translate contributes away from the south pole. -/
def Sparse (f : X → E n × ℝ) : Prop :=
  ∀ x (a b : G), a ≠ b → f (a • x) = e n ∨ f (b • x) = e n

theorem sparse_of_free [IsCancelSMul G X] (f : X → E n × ℝ)
    (h : ∀ x (a b : G), a • x ≠ b • x → f (a • x) = e n ∨ f (b • x) = e n) :
    Sparse G f := fun x a b hab => h x a b (fun h' => hab (IsCancelSMul.right_cancel a b x h'))

variable [Fintype G] (f : X → E n × ℝ)

/-- The finite sum with the south pole as origin. -/
def fold (x : X) : E n × ℝ := e n + ∑ g : G, (f (g • x) - e n)

theorem invariant (a : G) (x : X) : fold G f (a • x) = fold G f x := by
  unfold fold
  congr 1
  apply Fintype.sum_equiv (Equiv.mulRight a)
  intro b
  rw [← mul_smul]
  rfl

theorem continuous_fold [TopologicalSpace X] [ContinuousConstSMul G X]
    (hc : Continuous f) : Continuous (fold G f) := by
  unfold fold
  exact continuous_const.add (continuous_finsetSum _ fun g _ =>
    (hc.comp (continuous_const_smul g)).sub continuous_const)

/-- A prescribed translate survives unchanged if all other translates vanish. -/
theorem single (x : X) (a : G) (h : ∀ b : G, b ≠ a → f (b • x) = e n) :
    fold G f x = f (a • x) := by
  classical
  unfold fold
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
    (fun b _ hb => sub_eq_zero.mpr (h b hb)), add_comm, sub_add_cancel]

theorem south (x : X) (h : ∀ b : G, f (b • x) = e n) : fold G f x = e n :=
  (single G f x 1 (fun b _ => h b)).trans (h 1)

theorem preserve (hs : Sparse G f) (x : X) (a : G) (h : f (a • x) ≠ e n) :
    fold G f x = f (a • x) :=
  single G f x a fun b hb => (hs x b a hb).resolve_right h

theorem sphere (hu : ∀ x, normSq (f x) = 1) (hs : Sparse G f) (x : X) :
    normSq (fold G f x) = 1 := by
  by_cases h : ∀ a : G, f (a • x) = e n
  · rw [south G f x h]
    simp [normSq, e]
  obtain ⟨a, ha⟩ := not_forall.mp h
  rw [preserve G f hs x a ha, hu]

variable (H : X × T → E n × ℝ)

/-- Orbit fold applied separately to each time slice. -/
def foldTime (z : X × T) : E n × ℝ := fold G (fun x => H (x,z.2)) z.1

theorem time_invariant (a : G) (x : X) (t : T) :
    foldTime G H (a • x,t) = foldTime G H (x,t) :=
  invariant G (fun y => H (y,t)) a x

theorem continuous_time [TopologicalSpace X] [TopologicalSpace T] [ContinuousConstSMul G X]
    (hc : Continuous H) : Continuous (foldTime G H) := by
  unfold foldTime fold
  exact continuous_const.add (continuous_finsetSum _ fun g _ =>
    (hc.comp ((continuous_fst.const_smul g).prodMk continuous_snd)).sub continuous_const)

theorem time_sphere (hu : ∀ z, normSq (H z) = 1)
    (hs : ∀ t, Sparse G (fun x => H (x,t))) (z : X × T) :
    normSq (foldTime G H z) = 1 :=
  sphere G (fun x => H (x,z.2)) (fun x => hu (x,z.2)) (hs z.2) z.1

theorem time_single (x : X) (t : T) (a : G)
    (h : ∀ b : G, b ≠ a → H (b • x,t) = e n) :
    foldTime G H (x,t) = H (a • x,t) :=
  single G (fun y => H (y,t)) x a h

theorem time_south (x : X) (t : T) (h : ∀ b : G, H (b • x,t) = e n) :
    foldTime G H (x,t) = e n :=
  south G (fun y => H (y,t)) x h

/-- The distinguished point can pass through the south pole. Its value is
retained throughout the family if every other translate stays there. -/
theorem time_preserve (x : X) (h : ∀ t, ∀ b : G, b ≠ 1 → H (b • x,t) = e n) (t : T) :
    foldTime G H (x,t) = H (x,t) := by
  rw [time_single G H x t 1 (h t), one_smul]

theorem time_constant (x : X) (v : E n × ℝ) (hv : ∀ t, H (x,t) = v)
    (h : ∀ t, ∀ b : G, b ≠ 1 → H (b • x,t) = e n) (t : T) :
    foldTime G H (x,t) = v :=
  (time_preserve G H x h t).trans (hv t)

#print axioms invariant
#print axioms sphere
#print axioms continuous_time
#print axioms time_sphere
#print axioms time_constant

end GrossCrossings.Directional.LensOrbitFold40
