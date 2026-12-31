import Mathlib.Data.ENat.Lattice
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UnitInterval

/-! Reduced topological complexity via open sets with continuous motion planners. -/

namespace GrossCrossings.Directional.LensTC30

/-- A continuous family of paths connecting the two coordinates of each pair in U. -/
def Planner {X : Type*} [TopologicalSpace X] (U : Set (X × X)) : Prop :=
  ∃ H : U × unitInterval → X, Continuous H ∧
    (∀ u : U, H (u, 0) = u.1.1) ∧ (∀ u : U, H (u, 1) = u.1.2)

/-- A cover by k open sets admitting planners. Repeated sets are allowed. -/
def Cover (X : Type*) [TopologicalSpace X] (k : ℕ) : Prop :=
  ∃ U : Fin k → Set (X × X), (∀ i, IsOpen (U i)) ∧ (∀ i, Planner (U i)) ∧
    ∀ z, ∃ i, z ∈ U i

/-- Reduced topological complexity, with value infinity if no finite cover exists. -/
noncomputable def tc (X : Type*) [TopologicalSpace X] : ℕ∞ :=
  ⨅ n : ℕ, ⨅ _ : Cover X (n + 1), (n : ℕ∞)

variable {X : Type*} [TopologicalSpace X]

/-- The endpoint map on the path space with its compact-open topology. -/
def endpoints (γ : C(unitInterval, X)) : X × X := (γ 0, γ 1)

theorem continuous_endpoints : Continuous (endpoints (X := X)) :=
  (continuous_eval_const (0 : unitInterval)).prodMk (continuous_eval_const (1 : unitInterval))

/-- A planner is equivalent to a continuous section of the endpoint map over U.
Only the parameter interval needs local compactness. -/
theorem planner_iff_exists_section {U : Set (X × X)} :
    Planner U ↔ ∃ s : U → C(unitInterval, X), Continuous s ∧
      ∀ u : U, endpoints (s u) = u.1 := by
  constructor
  · rintro ⟨H, hH, h₀, h₁⟩
    let F : C(U × unitInterval, X) := ⟨H, hH⟩
    exact ⟨F.curry, F.curry.continuous, fun u => Prod.ext (h₀ u) (h₁ u)⟩
  · rintro ⟨s, hs, hsec⟩
    let F : C(U, C(unitInterval, X)) := ⟨s, hs⟩
    exact ⟨F.uncurry, F.uncurry.continuous, fun u => congrArg Prod.fst (hsec u),
      fun u => congrArg Prod.snd (hsec u)⟩

/-- Repeat the last member of a nonempty indexed cover to reach any larger size. -/
theorem Cover.mono {m n : ℕ} (h : Cover X (m + 1)) (hmn : m ≤ n) : Cover X (n + 1) := by
  obtain ⟨U, hopen, hplan, hcover⟩ := h
  let f : Fin (n + 1) → Fin (m + 1) :=
    fun i => ⟨min i.val m, Nat.lt_succ_of_le (min_le_right _ _)⟩
  refine ⟨fun i => U (f i), fun i => hopen (f i), fun i => hplan (f i), fun z => ?_⟩
  obtain ⟨j, hj⟩ := hcover z
  let i : Fin (n + 1) := ⟨j.val, j.isLt.trans_le (Nat.succ_le_succ hmn)⟩
  have hf : f i = j := Fin.ext (min_eq_left (Nat.le_of_lt_succ j.isLt))
  refine ⟨i, ?_⟩
  change z ∈ U (f i)
  rwa [hf]

/-- A finite upper bound on reduced topological complexity is witnessed by a cover. -/
theorem tc_le_iff {n : ℕ} : tc X ≤ (n : ℕ∞) ↔ Cover X (n + 1) := by
  constructor
  · intro h
    have hlt : tc X < ((n + 1 : ℕ) : ℕ∞) :=
      h.trans_lt (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n))
    unfold tc at hlt
    obtain ⟨m, hm⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hcover, hmn⟩ := iInf_lt_iff.mp hm
    exact hcover.mono (Nat.le_of_lt_succ (ENat.natCast_lt_natCast.mp hmn))
  · intro h
    exact iInf_le_of_le n (iInf_le_of_le h le_rfl)

end GrossCrossings.Directional.LensTC30
