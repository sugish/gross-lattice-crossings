import GrossCrossings.Directional.LensPrism30
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Abel

/-! # Boundaries and support of chains on finite lists of points

The length counts vertices. In particular the boundary of every one-vertex
chain evaluates a cochain at the empty list.
-/

noncomputable section

namespace GrossCrossings.Directional.LensChain30

abbrev Co (X : Type*) := List X → ZMod 3

abbrev Ch (X : Type*) := Co X →ₗ[ZMod 3] ZMod 3

variable {X : Type*}

open LensPrism30 (δ)

theorem δ_add (c d : Co X) : δ (c + d) = δ c + δ d := funext (LensPrism30.δ_add c d)

theorem δ_smul (a : ZMod 3) (c : Co X) : δ (a • c) = a • δ c := by
  funext s
  induction s generalizing c with
  | nil => simp [δ]
  | cons x s ih =>
    simp only [LensPrism30.δ_cons, Pi.smul_apply]
    rw [show (fun l => a • c (x :: l)) = a • (fun l => c (x :: l)) from rfl,
      ih, Pi.smul_apply, smul_sub]

private def deltaLinear : Co X →ₗ[ZMod 3] Co X where
  toFun := δ
  map_add' := δ_add
  map_smul' := δ_smul

theorem δ_sub (c d : Co X) : δ (c - d) = δ c - δ d :=
  map_sub deltaLinear c d

theorem δ_δ (c : Co X) : δ (δ c) = 0 := funext (LensPrism30.δ_δ c)

theorem δ_map (f : X → X) (c : Co X) (s : List X) :
    δ (fun l => c (l.map f)) s = δ c (s.map f) := LensPrism30.δ_map f c s

def bd (A : Ch X) : Ch X := A.comp deltaLinear

def push (f : X → X) (A : Ch X) : Ch X where
  toFun c := A (fun s => c (s.map f))
  map_add' c d := map_add A (fun s => c (s.map f)) (fun s => d (s.map f))
  map_smul' a c := map_smul A a (fun s => c (s.map f))

def pt (x : X) : Ch X where
  toFun c := c [x]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem bd_apply (A : Ch X) (c : Co X) : bd A c = A (δ c) := rfl

@[simp] theorem push_apply (f : X → X) (A : Ch X) (c : Co X) :
    push f A c = A (fun s => c (s.map f)) := rfl

@[simp] theorem pt_apply (x : X) (c : Co X) : pt x c = c [x] := rfl

theorem bd_bd (A : Ch X) : bd (bd A) = 0 := by
  apply LinearMap.ext
  intro c
  simp [δ_δ]

theorem bd_add (A B : Ch X) : bd (A + B) = bd A + bd B :=
  LinearMap.ext fun _ => rfl

theorem bd_sub (A B : Ch X) : bd (A - B) = bd A - bd B :=
  LinearMap.ext fun _ => rfl

theorem bd_push (f : X → X) (A : Ch X) : bd (push f A) = push f (bd A) := by
  apply LinearMap.ext
  intro c
  exact congrArg A (funext fun s => (δ_map f c s).symm)

theorem push_push (f g : X → X) (A : Ch X) :
    push f (push g A) = push (f ∘ g) A := by
  apply LinearMap.ext
  intro c
  simp

theorem push_id (A : Ch X) : push id A = A := by
  apply LinearMap.ext
  intro c
  simp

theorem push_add (f : X → X) (A B : Ch X) : push f (A + B) = push f A + push f B :=
  LinearMap.ext fun _ => rfl

theorem push_sub (f : X → X) (A B : Ch X) : push f (A - B) = push f A - push f B :=
  LinearMap.ext fun _ => rfl

theorem push_comm {f g : X → X} (h : Function.Commute f g) (A : Ch X) :
    push f (push g A) = push g (push f A) := by
  rw [push_push, push_push, show f ∘ g = g ∘ f from funext h]

theorem push_cube {f : X → X} (h : ∀ x, f (f (f x)) = x) (A : Ch X) :
    push f (push f (push f A)) = A := by
  rw [push_push, push_push, show (f ∘ f) ∘ f = id from funext h, push_id]

theorem bd_pt (x y : X) : bd (pt x) = bd (pt y) := by
  apply LinearMap.ext
  intro c
  simp [δ]

variable [MetricSpace X] {D E : Set X} {ε ε' : ℝ} {n : ℕ} {A B : Ch X}

def Small (D : Set X) (ε : ℝ) (n : ℕ) (s : List X) : Prop :=
  s.length = n ∧ (∀ x ∈ s, x ∈ D) ∧ ∀ x ∈ s, ∀ y ∈ s, dist x y < ε

def Held (D : Set X) (ε : ℝ) (n : ℕ) (A : Ch X) : Prop :=
  ∀ c : Co X, (∀ s, Small D ε n s → c s = 0) → A c = 0

theorem Small.map {s : List X} (hs : Small D ε n s) (f : X → X) (hi : Isometry f)
    (hm : Set.MapsTo f D E) : Small E ε n (s.map f) := by
  refine ⟨(List.length_map (f := f)).trans hs.1, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact hm (hs.2.1 u hu)
  · intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    rw [hi.dist_eq]
    exact hs.2.2 u hu v hv

theorem Small.mono {s : List X} (hs : Small D ε n s) (hd : D ⊆ E) (he : ε ≤ ε') :
    Small E ε' n s :=
  ⟨hs.1, fun x hx => hd (hs.2.1 x hx), fun x hx y hy => (hs.2.2 x hx y hy).trans_le he⟩

theorem Held.add (hA : Held D ε n A) (hB : Held D ε n B) : Held D ε n (A + B) := by
  intro c hc
  simp [hA c hc, hB c hc]

theorem Held.sub (hA : Held D ε n A) (hB : Held D ε n B) : Held D ε n (A - B) := by
  intro c hc
  simp [hA c hc, hB c hc]

theorem Held.push (hA : Held D ε n A) (f : X → X) (hi : Isometry f)
    (hm : Set.MapsTo f D E) : Held E ε n (push f A) := by
  intro c hc
  exact hA (fun s => c (s.map f)) (fun s hs => hc _ (hs.map f hi hm))

theorem Held.mono (hA : Held D ε n A) (hd : D ⊆ E) (he : ε ≤ ε') : Held E ε' n A := by
  intro c hc
  exact hA c (fun s hs => hc s (hs.mono hd he))

theorem Held.pt {x : X} (hx : x ∈ D) (he : 0 < ε) : Held D ε 1 (pt x) := by
  intro c hc
  exact hc [x] (by simp [Small, hx, he])

end GrossCrossings.Directional.LensChain30
