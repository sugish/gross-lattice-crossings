import GrossCrossings.Directional.LensChain32
import GrossCrossings.Directional.LensShrink30
import Mathlib.Algebra.Module.ZMod

/-! # Filling small cycles in a compact contractible subset

The same radius works in all degrees. The prisms join consecutive stages of
a sampled contraction. At the final stage a cone fills the collapsed cycle,
including in degree zero, where the empty list represents the augmentation.
-/

noncomputable section

namespace GrossCrossings.Directional.LensFill32

open LensChain32
open LensPrism32 (δ P)

variable {p : ℕ} [NeZero p] {X : Type*}

private def prism (u v : X → X) (A : Ch p X) : Ch p X :=
  let op : Co p X →+ Co p X :=
    { toFun := P u v
      map_zero' := funext (LensPrism32.P_zero u v)
      map_add' := fun c d => funext (LensPrism32.P_add u v c d) }
  A.comp (op.toZModLinearMap p)

private theorem bd_prism (u v : X → X) {A : Ch p X} (hz : bd A = 0) :
    bd (prism u v A) = push v A - push u A := by
  apply LinearMap.ext
  intro c
  change A (P u v (δ c)) = A (fun s => c (s.map v)) - A (fun s => c (s.map u))
  have h : A (δ (P u v c)) = 0 := by rw [← bd_apply, hz, LinearMap.zero_apply]
  rw [← add_zero (A _), ← h, ← map_add, ← map_sub]
  exact congrArg A (funext (LensPrism32.P_δ_add_δ_P u v c))

private def cone (base : X) (A : Ch p X) : Ch p X where
  toFun c := A (fun s => c (base :: s))
  map_add' c d := map_add A (fun s => c (base :: s)) (fun s => d (base :: s))
  map_smul' a c := map_smul A a (fun s => c (base :: s))

private theorem bd_cone (base : X) {A : Ch p X} (hz : bd A = 0) :
    bd (cone base A) = A := by
  apply LinearMap.ext
  intro c
  change A (c - δ (fun s => c (base :: s))) = A c
  rw [map_sub, ← bd_apply, hz, LinearMap.zero_apply, sub_zero]

variable [MetricSpace X] {D : Set X} {ε r : ℝ} {n : ℕ} {A : Ch p X}

private theorem push_start (ha : Held D r n A) {u : X → X} (h : ∀ x ∈ D, u x = x) :
    push u A = A := by
  apply LinearMap.ext
  intro c
  rw [push_apply, ← sub_eq_zero, ← map_sub]
  apply ha
  intro s hs
  have he : s.map u = s.map id := List.map_congr_left (fun x hx => h x (hs.2.1 x hx))
  change c (s.map u) - c s = 0
  rw [he, List.map_id, sub_self]

private theorem held_cone (ha : Held D r n A) {base : X} (hbase : base ∈ D) (he : 0 < ε)
    {v : X → X} (h : ∀ x ∈ D, v x = base) :
    Held D ε (n + 1) (cone base (push v A)) := by
  intro c hc
  apply ha (fun s => c (base :: s.map v))
  intro s hs
  have hconst (y : X) (hy : y ∈ base :: s.map v) : y = base := by
    rcases List.mem_cons.mp hy with h' | h'
    · exact h'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h'
    exact h x (hs.2.1 x hx)
  apply hc
  refine ⟨by simp [hs.1], ?_, ?_⟩
  · intro y hy
    rw [hconst y hy]
    exact hbase
  · intro x hx y hy
    rw [hconst x hx, hconst y hy, dist_self]
    exact he

private theorem held_prism (ha : Held D r n A) (f : ℕ → X → X)
    (hm : ∀ i x, x ∈ D → f i x ∈ D)
    (hd : ∀ i j : ℕ, i ≤ j + 1 → j ≤ i + 1 →
      ∀ x ∈ D, ∀ y ∈ D, dist x y < r → dist (f i x) (f j y) < ε) (k : ℕ) :
    Held D ε (n + 1) (prism (f k) (f (k + 1)) A) := by
  intro c hc
  apply ha (P (f k) (f (k + 1)) c)
  intro s hs
  apply LensPrism32.P_eq_zero
  intro t ht hm'
  apply hc
  refine ⟨ht.trans (congrArg (· + 1) hs.1), ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha', rfl | rfl⟩ := hm' x hx
    · exact hm _ a (hs.2.1 a ha')
    · exact hm _ a (hs.2.1 a ha')
  · intro x hx y hy
    obtain ⟨a, ha', hxa⟩ := hm' x hx
    obtain ⟨b, hb', hyb⟩ := hm' y hy
    have hab (i j : ℕ) (hij : i ≤ j + 1) (hji : j ≤ i + 1) :=
      hd i j hij hji a (hs.2.1 a ha') b (hs.2.1 b hb') (hs.2.2 a ha' b hb')
    rcases hxa with rfl | rfl <;> rcases hyb with rfl | rfl <;>
      exact hab _ _ (by omega) (by omega)

/-- Every sufficiently small cycle in a compact contractible subset bounds
at the prescribed scale, uniformly in the number of vertices. -/
theorem fill {D : Set X} (hd : IsCompact D) (hc : ContractibleSpace ↥D)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (n : ℕ) (A : Ch p X), Held D r n A → bd A = 0 →
      ∃ B : Ch p X, Held D ε (n + 1) B ∧ bd B = A := by
  obtain ⟨base, N, f, r, hbase, hr, h0, hN, hm, hdist⟩ := LensShrink30.shrink hd hc he
  refine ⟨r, hr, ?_⟩
  intro n A ha hz
  have trace (k : ℕ) : ∃ B : Ch p X, Held D ε (n + 1) B ∧ bd B = push (f k) A - A := by
    induction k with
    | zero =>
      refine ⟨0, fun _ _ => rfl, ?_⟩
      rw [push_start ha h0, sub_self]
      exact LinearMap.ext fun _ => rfl
    | succ k ih =>
      obtain ⟨B, hb, hb'⟩ := ih
      refine ⟨_, (held_prism ha f hm hdist k).add hb, ?_⟩
      rw [bd_add, bd_prism _ _ hz, hb', sub_add_sub_cancel]
  obtain ⟨B, hb, hb'⟩ := trace N
  have hz' : bd (push (f N) A) = 0 := by
    rw [bd_push, hz]
    exact LinearMap.ext fun _ => rfl
  refine ⟨_, (held_cone ha hbase he hN).sub hb, ?_⟩
  rw [bd_sub, bd_cone base hz', hb', sub_sub_cancel]

#print axioms fill

end GrossCrossings.Directional.LensFill32
