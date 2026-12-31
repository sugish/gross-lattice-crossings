import GrossCrossings.Directional.LensCarrier40
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Continuous barycenter moves in a join of polygons

A common clock depends on face cardinalities. This permits deletion of
zero-weight faces without changing the map. The last interval contracts
the chosen vertices to one more fixed vertex.
-/

noncomputable section

namespace GrossCrossings.Directional.LensCarrierPath40

open Finset LensCarrier40

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {n : ℕ}

private def clip (s : ℝ) := min 1 (max 0 s)

private theorem clip_zero {s : ℝ} (h : s ≤ 0) : clip s = 0 := by
  simp [clip, max_eq_left h]

private theorem clip_one {s : ℝ} (h : 1 ≤ s) : clip s = 1 :=
  min_eq_left (h.trans (le_max_right _ _))

def bary (S : Finset (ι × κ)) (z : ι × κ) : ℝ :=
  if z ∈ S then (S.card : ℝ)⁻¹ else 0

def vertex (v z : ι × κ) : ℝ := if z = v then 1 else 0

private def mix (s : ℝ) (a b : ι × κ → ℝ) (z : ι × κ) :=
  clip s * a z + (1 - clip s) * b z

variable (u : ι → κ) (pick : Finset (ι × κ) → ι) (v : ι)

private def slide (S : Finset (ι × κ)) (s : ℝ) : ι × κ → ℝ :=
  mix (s - S.card) (bary S) (vertex (target u pick S))

variable (F : Fin (n + 1) → Finset (ι × κ))

def path (a : Fin (n + 1) → ℝ) (s : ℝ) : ι × κ → ℝ :=
  mix (s + 1) (fun z => ∑ i, a i * slide u pick (F i) s z) (vertex (v, u v))

/-- The common clock runs down from `C+1` to `-1`, with `C` an upper
bound for all face sizes under consideration. -/
def homotopy (C : ℕ) (w : (Fin (n + 1) → ℝ) × unitInterval) : ι × κ → ℝ :=
  path u pick v F w.1 ((C : ℝ) + 1 - ((C : ℝ) + 2) * w.2.val)

theorem continuous_homotopy (C : ℕ) : Continuous (homotopy u pick v F C) := by
  apply continuous_pi
  intro z
  unfold homotopy path slide mix clip
  fun_prop

theorem initial (hF : StrictMono F) {C : ℕ} (hC : (F (Fin.last n)).card ≤ C)
    (a : Fin (n + 1) → ℝ) :
    homotopy u pick v F C (a, 0) = fun z => ∑ i, a i * bary (F i) z := by
  funext z
  have h0 : 0 ≤ (C : ℝ) := Nat.cast_nonneg _
  have hclip (i : Fin (n + 1)) : clip ((C : ℝ) + 1 - (F i).card) = 1 := by
    have hi : (F i).card ≤ C := (card_le_card (hF.monotone (Fin.le_last i))).trans hC
    have h : ((F i).card : ℝ) ≤ (C : ℝ) := by exact_mod_cast hi
    exact clip_one (by linarith)
  have he : clip ((C : ℝ) + 1 + 1) = 1 := clip_one (by linarith)
  simp [homotopy, path, slide, mix, hclip, he]

theorem final (C : ℕ) (a : Fin (n + 1) → ℝ) :
    homotopy u pick v F C (a, 1) = vertex (v, u v) := by
  funext z
  have he : clip (1 - 2 + 1) = 0 := clip_zero (by linarith)
  simp [homotopy, path, mix, he]

/-- Agreement along a subchain, even if its largest face is smaller. -/
theorem subchain {m : ℕ} (e : Fin (m + 1) ↪ Fin (n + 1))
    (a : Fin (n + 1) → ℝ) (ha : ∀ i, i ∉ Set.range e → a i = 0)
    (C : ℕ) (t : unitInterval) :
    homotopy u pick v (F ∘ e) C (a ∘ e, t) = homotopy u pick v F C (a, t) := by
  funext z
  unfold homotopy path mix
  congr 2
  apply Fintype.sum_of_injective e e.injective
  · intro i hi
    simp [ha i hi]
  · intro i
    rfl

section
variable [Fintype ι] [Fintype κ]

def Probability (x : ι × κ → ℝ) : Prop :=
  (∀ z, 0 ≤ x z) ∧ ∑ z, x z = 1

private theorem vertex_prob (w : ι × κ) : Probability (vertex w) := by
  refine ⟨fun z => ?_, by simp [vertex]⟩
  unfold vertex
  split <;> simp

private theorem bary_prob {S : Finset (ι × κ)} (hS : S.Nonempty) :
    Probability (bary S) := by
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
  constructor
  · intro z
    unfold bary
    split
    · exact (inv_pos.mpr hc).le
    · exact le_rfl
  · unfold bary
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hc.ne'

omit [DecidableEq ι] [DecidableEq κ] in
private theorem mix_prob {x y : ι × κ → ℝ} (hx : Probability x) (hy : Probability y)
    (s : ℝ) : Probability (mix s x y) := by
  have h : 0 ≤ clip s := le_min zero_le_one (le_max_left _ _)
  have h' : clip s ≤ 1 := min_le_left _ _
  constructor
  · intro z
    exact add_nonneg (mul_nonneg h (hx.1 z)) (mul_nonneg (sub_nonneg.mpr h') (hy.1 z))
  · unfold mix
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hx.2, hy.2, mul_one, mul_one]
    linarith

theorem probability (hF : StrictMono F) (h₀ : (F 0).Nonempty)
    {a : Fin (n + 1) → ℝ} (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1)
    (C : ℕ) (t : unitInterval) : Probability (homotopy u pick v F C (a, t)) := by
  unfold homotopy path
  apply mix_prob _ (vertex_prob _)
  have hs (i : Fin (n + 1)) (s : ℝ) : Probability (slide u pick (F i) s) :=
    mix_prob (bary_prob (h₀.mono (hF.monotone (Fin.zero_le i)))) (vertex_prob _) _
  constructor
  · intro z
    exact sum_nonneg (fun i _ => mul_nonneg (ha i) ((hs i _).1 z))
  · rw [sum_comm]
    refine (sum_congr rfl fun i _ => ?_).trans hsum
    rw [← mul_sum, (hs i _).2, mul_one]

def support (x : ι × κ → ℝ) : Finset (ι × κ) := univ.filter fun z => x z ≠ 0

/-- While the clock runs through [k,k+1], every vertex of positive
weight belongs to one of the two cuts. -/
private theorem support_move (a : Fin (n + 1) → ℝ) {s : ℝ} {k : ℕ}
    (hlo : (k : ℝ) ≤ s) (hhi : s < (k : ℝ) + 1) :
    support (path u pick v F a s) ⊆ cut F u pick (k + 1) ∪ cut F u pick k := by
  intro z hz
  by_contra h
  have hn := (mem_filter.mp hz).2
  apply hn
  have hs : 0 ≤ s := (Nat.cast_nonneg k).trans hlo
  have hc : clip (s + 1) = 1 := clip_one (by linarith)
  simp only [path, mix, hc, one_mul, sub_self, zero_mul, add_zero]
  apply sum_eq_zero
  intro i _
  have hleft : clip (s - (F i).card) * bary (F i) z = 0 := by
    by_cases hl : (F i).card < k + 1
    · have hnot : z ∉ F i := by
        intro hm
        apply h
        exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨i, mem_univ _, by rwa [if_pos hl]⟩))
      simp [bary, hnot]
    · have hle : (k : ℝ) + 1 ≤ (F i).card := by exact_mod_cast (le_of_not_gt hl)
      rw [clip_zero (by linarith), zero_mul]
  have hright :
      (1 - clip (s - (F i).card)) * vertex (target u pick (F i)) z = 0 := by
    by_cases hr : (F i).card < k
    · have hle : ((F i).card : ℝ) + 1 ≤ k := by exact_mod_cast hr
      rw [clip_one (by linarith), sub_self, zero_mul]
    · have hnot : z ≠ target u pick (F i) := by
        intro he
        apply h
        exact mem_union.mpr (Or.inr (mem_biUnion.mpr
          ⟨i, mem_univ _, by rw [if_neg hr, mem_singleton]; exact he⟩))
      simp [vertex, hnot]
  simp only [slide, mix, hleft, hright, zero_add, mul_zero]

private theorem support_finish (a : Fin (n + 1) → ℝ) {s : ℝ} (hs : s ≤ 0) :
    support (path u pick v F a s) ⊆ insert (v, u v) (cut F u pick 0) := by
  intro z hz
  by_contra h
  have hn := (mem_filter.mp hz).2
  have hv : z ≠ (v, u v) := fun he => h (mem_insert.mpr (Or.inl he))
  have hf (i : Fin (n + 1)) : slide u pick (F i) s z = 0 := by
    have he : z ≠ target u pick (F i) := by
      intro he
      apply h
      rw [cut_final]
      exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨i, mem_univ _, he.symm⟩))
    have h0 := Nat.cast_nonneg (α := ℝ) (F i).card
    have hc : clip (s - (F i).card) = 0 := clip_zero (by linarith)
    simp [slide, mix, hc, vertex, he]
  apply hn
  simp [path, mix, hf, vertex, hv]

/-- The actual support throughout the interpolation is an allowed face
with at most one more vertex than the top face of the chain. -/
theorem support_bound {R : ι → κ → κ → Prop} (hF : StrictMono F)
    (h₀ : (F 0).Nonempty) (hc : Compatible R (F (Fin.last n)))
    (hpick : ∀ i, Unused (F i) (pick (F i)))
    (a : Fin (n + 1) → ℝ) (C : ℕ) (t : unitInterval) :
    Compatible R (support (homotopy u pick v F C (a, t))) ∧
      (support (homotopy u pick v F C (a, t))).card ≤ (F (Fin.last n)).card + 1 := by
  let s := (C : ℝ) + 1 - ((C : ℝ) + 2) * t.val
  by_cases hs : 0 ≤ s
  · exact move u pick hF hc hpick ⌊s⌋₊
      (support_move u pick v F a (Nat.floor_le hs) (Nat.lt_floor_add_one s))
  · exact finish u pick hF h₀ v (support_finish u pick v F a (le_of_not_ge hs))

end

#print axioms continuous_homotopy
#print axioms initial
#print axioms final
#print axioms subchain
#print axioms probability
#print axioms support_bound

end GrossCrossings.Directional.LensCarrierPath40
