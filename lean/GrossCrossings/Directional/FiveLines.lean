import Mathlib.Data.List.Sublists

/-!
# Integral configurations of short lines in dimension three

Fix three independent short directions as coordinate axes. In that basis
assume every determinant of three short primitive representatives has absolute
value at most one. This file passes from that condition on an arbitrary set
of integer triples to a finite list. Representatives are signed by making the
first nonzero coordinate positive. No metric or probability is used here.
-/

namespace GrossCrossings.Directional.Five

abbrev Vec := ℤ × ℤ × ℤ

def e₁ : Vec := (1,0,0)
def e₂ : Vec := (0,1,0)
def e₃ : Vec := (0,0,1)

def axes : List Vec := [e₁,e₂,e₃]

/-- The ten possible non-axial primitive representatives. -/
def extras : List Vec :=
  [(1,-1,0), (1,0,-1), (0,1,-1), (1,1,0), (1,0,1), (0,1,1),
   (1,1,1), (1,1,-1), (1,-1,1), (1,-1,-1)]

def Positive (v : Vec) : Prop :=
  0 < v.1 ∨ (v.1 = 0 ∧ (0 < v.2.1 ∨ (v.2.1 = 0 ∧ 0 < v.2.2)))

instance (v : Vec) : Decidable (Positive v) := by unfold Positive; infer_instance

def det (x y z : Vec) : ℤ :=
  x.1 * (y.2.1 * z.2.2 - y.2.2 * z.2.1) -
  x.2.1 * (y.1 * z.2.2 - y.2.2 * z.1) +
  x.2.2 * (y.1 * z.2.1 - y.2.1 * z.1)

def Bounded (P : Vec → Prop) : Prop :=
  ∀ x, P x → ∀ y, P y → ∀ z, P z → (det x y z).natAbs ≤ 1

def accepts (s : List Vec) : Bool :=
  s.all fun x => s.all fun y => s.all fun z => decide ((det x y z).natAbs ≤ 1)

theorem accepts_iff {s : List Vec} : accepts s = true ↔ Bounded (· ∈ s) := by
  simp [accepts, List.all_eq_true, Bounded]

theorem list_bound {s t : List Vec} (hs : s ⊆ t) (ht : accepts t = true) :
    accepts s = true := by
  apply accepts_iff.mpr
  exact fun x hx y hy z hz => accepts_iff.mp ht x (hs hx) y (hs hy) z (hs hz)

theorem possible {P : Vec → Prop} (ha : ∀ x ∈ axes, P x)
    (hd : Bounded P) {v : Vec} (hv : P v) (hp : Positive v) :
    v ∈ extras ++ axes := by
  obtain ⟨a,b,c⟩ := v
  have h₁ := hd _ hv e₂ (ha _ (by simp [axes])) e₃ (ha _ (by simp [axes]))
  have h₂ := hd e₁ (ha _ (by simp [axes])) _ hv e₃ (ha _ (by simp [axes]))
  have h₃ := hd e₁ (ha _ (by simp [axes])) e₂ (ha _ (by simp [axes])) _ hv
  simp [det, e₁, e₂, e₃] at h₁ h₂ h₃
  have small (x : ℤ) (hx : x.natAbs ≤ 1) : x ∈ ([-1,0,1] : List ℤ) := by
    simp
    omega
  have cube : ∀ x ∈ ([-1,0,1] : List ℤ), ∀ y ∈ ([-1,0,1] : List ℤ),
      ∀ z ∈ ([-1,0,1] : List ℤ), Positive (x,y,z) → (x,y,z) ∈ extras ++ axes := by
    decide +kernel
  exact cube a (small _ h₁) b (small _ h₂) c (small _ h₃) hp

/-- Generate all feasible subsets in a fixed order. A forbidden minor
remains forbidden after adding a line, so pruning loses no solution. -/
def build : List Vec → List (List Vec)
  | [] => [axes]
  | a :: as =>
    let prev := build as
    prev ++ ((prev.map (a :: ·)).filter accepts)

def configs := build extras

theorem enum_complete {xs ys : List Vec} (hs : xs.Sublist ys)
    (hd : accepts (xs ++ axes) = true) : xs ++ axes ∈ build ys := by
  induction hs with
  | slnil => simp [build]
  | cons a _ ih =>
    rw [build]
    exact List.mem_append_left _ (ih hd)
  | @cons_cons bs cs a _ ih =>
    have ht : accepts (bs ++ axes) = true := list_bound (List.sublist_cons_self a _).subset hd
    rw [build]
    apply List.mem_append_right
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨_, ih ht, rfl⟩, hd⟩

theorem enum_sound {xs ys : List Vec} (hs : xs ∈ build ys) :
    accepts xs = true ∧ ∃ as : List Vec, as.Sublist ys ∧ xs = as ++ axes := by
  induction ys generalizing xs with
  | nil =>
    simp only [build, List.mem_singleton] at hs
    subst xs
    exact ⟨by decide +kernel, [], .slnil, rfl⟩
  | cons a ys ih =>
    rw [build] at hs
    rcases List.mem_append.mp hs with h | h
    · obtain ⟨hd, as, hsub, hEq⟩ := ih h
      exact ⟨hd, as, hsub.cons a, hEq⟩
    · obtain ⟨hm,hd⟩ := List.mem_filter.mp h
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
      obtain ⟨_,as,hsub,rfl⟩ := ih hw
      exact ⟨hd, a :: as, hsub.cons_cons a, rfl⟩

/-- All projections of a genuine signed choice of lines onto the short
coordinate axes occur. The determinant test supplies the coordinate bounds,
so no hypothesis that the predicate was already finite is needed. -/
theorem represent (P : Vec → Prop) (ha : ∀ x ∈ axes, P x)
    (hd : Bounded P) (hp : ∀ x, P x → Positive x) :
    ∃ s ∈ configs, ∀ x, x ∈ s ↔ P x := by
  classical
  let as := extras.filter (fun x => decide (P x))
  have he : ∀ x, x ∈ as ++ axes ↔ P x := by
    intro x
    simp only [as, List.mem_append, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (⟨_, h⟩ | h)
      · exact h
      · exact ha x h
    · intro h
      rcases List.mem_append.mp (possible ha hd h (hp _ h)) with hx | hx
      · exact .inl ⟨hx,h⟩
      · exact .inr hx
  refine ⟨as ++ axes, enum_complete (List.filter_sublist) ?_, he⟩
  apply accepts_iff.mpr
  exact fun x hx y hy z hz => hd x ((he x).mp hx) y ((he y).mp hy) z ((he z).mp hz)

theorem all_candidates : extras.sublists.length = 1024 := by
  rw [List.length_sublists]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem surviving : configs.length = 51 := by decide +kernel

end GrossCrossings.Directional.Five
