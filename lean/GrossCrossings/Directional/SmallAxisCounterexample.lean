import GrossCrossings.Directional.AxisWitnessBridge
import GrossCrossings.Directional.IsometricCounts

/-!
# Why the small-axis test at 15 needs the block condition

At p = 101 two polar matrices have the same reduced binary block
(k,b,W) = (1,4,1). Their axes both have norm 15. The cross residues
1 and 4 have equal squares modulo 15 but disagree up to sign.
The two primitive counts first differ at 27 and in reverse at 28.
-/

open Matrix
namespace GrossCrossings.Directional.Axis15

open WitnessBridge

def left : Mat := polar 7 1 1 4 1 0
def right : Mat := polar 7 1 1 4 0 (-2)

theorem models : Nat.Prime 101 ∧ Admissible 101 left ∧ Admissible 101 right ∧
    occurs left 15 ∧ occurs right 15 := by
  refine ⟨by decide, ⟨?_,⟨7,1,1,4,1,0,rfl⟩,Or.inl ⟨?_,?_⟩⟩,
    ⟨?_,⟨7,1,1,4,0,-2,rfl⟩,Or.inl ⟨?_,?_⟩⟩,
    ⟨(0,0,1),?_,?_⟩, ⟨(0,0,1),?_,?_⟩⟩ <;>
    simp only [left,right,sixPrimitive,WitnessBridge.norm,Glue.value,polar,
      det_fin_three,adjugate_fin_three,Matrix.cons_val,Matrix.of_apply] <;>
    norm_num

private def Expansion (M : Mat) (a t : ℤ) : Prop :=
  ∀ x y z : ℤ, 15 * norm M (x,y,z) =
    101*(15*x^2+(x-2*y)^2)+(a*x+t*y+15*z)^2

private theorem expansions : Expansion left (-8) 1 ∧ Expansion right (-2) 4 := by
  constructor <;> intro x y z <;>
    simp only [left,right,WitnessBridge.norm,Glue.value,polar,adjugate_fin_three,
      Matrix.cons_val,Matrix.of_apply] <;> ring

private theorem unit_cases {x : ℤ} (h : x^2 ≤ 1) :
    x = 0 ∨ x = 1 ∨ x = -1 := by
  have hl : -1 ≤ x := by nlinarith
  have hu : x ≤ 1 := by nlinarith
  omega

/-- All positive shells through 28 lie on just two coordinate lines. -/
private theorem restrict {M : Mat} {a t b m : ℤ}
    (he : Expansion M a t) (ht : -4 ≤ t ∧ t ≤ 4)
    (hb : 15*b = 404+t^2) (hm : 0 < m) (hm' : m ≤ 28)
    (w : Point) (hw : norm M w = m) :
    (m = 15 ∧ (w = (0,0,1) ∨ w = (0,0,-1))) ∨
    (m = b ∧ (w = (0,1,0) ∨ w = (0,-1,0))) := by
  obtain ⟨x,y,z⟩ := w
  have h := he x y z
  rw [hw] at h
  have hx : x = 0 := by
    by_contra hn
    have : 1 ≤ x^2 := by have := sq_pos_of_ne_zero hn; omega
    linarith only [this,hm',h,sq_nonneg (x-2*y),sq_nonneg (a*x+t*y+15*z)]
  subst x
  have hy : y^2 ≤ 1 := by
    have : 404*y^2 ≤ 15*m := by linarith only [h,sq_nonneg (t*y+15*z)]
    omega
  by_cases hyz : y = 0
  · subst y
    have hz : z^2 ≤ 1 := by
      have : m = 15*z^2 := by linarith only [h]
      omega
    left
    rcases unit_cases hz with rfl | rfl | rfl
    · linarith only [h,hm]
    · exact ⟨by linarith only [h], Or.inl rfl⟩
    · exact ⟨by linarith only [h], Or.inr rfl⟩
  · right
    have hy1 := (unit_cases hy).resolve_left hyz
    have hy2 : y^2 = 1 := by rcases hy1 with rfl|rfl <;> decide
    have hq : (t*y+15*z)^2 ≤ 16 := by linarith only [h,hy2,hm']
    have hq' : -4 ≤ t*y+15*z ∧ t*y+15*z ≤ 4 := by constructor <;> nlinarith only [hq]
    have hz : z = 0 := by
      rcases hy1 with rfl|rfl <;> simp only [mul_neg,mul_one] at hq' <;> omega
    subst z
    rcases hy1 with rfl|rfl
    · exact ⟨by linarith only [h,hb], Or.inl rfl⟩
    · exact ⟨by linarith only [h,hb], Or.inr rfl⟩

private theorem counts {M : Mat} {a t b m : ℤ}
    (he : Expansion M a t) (ht : -4 ≤ t ∧ t ≤ 4)
    (hb : 15*b = 404+t^2) (hb' : 15 < b) (hm : 0 < m) (hm' : m ≤ 28) :
    count M m = if m = 15 ∨ m = b then 2 else 0 := by
  change (shell M m).ncard = _
  by_cases h : m = 15 ∨ m = b
  · rw [if_pos h]
    rcases h with rfl | rfl
    · have e : shell M 15 = {(0,0,1),(0,0,-1)} := by
        ext w
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
        constructor
        · intro hw
          exact ((restrict he ht hb hm hm' w hw.2).resolve_right
            (fun h => (ne_of_lt hb') h.1)).2
        · rintro (rfl|rfl)
          · exact ⟨by simp [sixPrimitive],by linarith only [he 0 0 1]⟩
          · exact ⟨by simp [sixPrimitive],by linarith only [he 0 0 (-1)]⟩
      rw [e,Set.ncard_pair (by decide)]
    · have e : shell M m = {(0,1,0),(0,-1,0)} := by
        ext w
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
        constructor
        · intro hw
          exact ((restrict he ht hb hm hm' w hw.2).resolve_left
            (fun h => (ne_of_gt hb') h.1)).2
        · rintro (rfl|rfl)
          · exact ⟨by simp [sixPrimitive],by linarith only [he 0 1 0,hb]⟩
          · exact ⟨by simp [sixPrimitive],by linarith only [he 0 (-1) 0,hb]⟩
      rw [e,Set.ncard_pair (by decide)]
  · have e : shell M m = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro w hw
      exact h ((restrict he ht hb hm hm' w hw.2).imp And.left And.left)
    rw [e,Set.ncard_empty,if_neg h]

theorem counts_through_28 {m : ℤ} (hm : 0 < m) (hm' : m ≤ 28) :
    count left m = (if m = 15 ∨ m = 27 then 2 else 0) ∧
    count right m = (if m = 15 ∨ m = 28 then 2 else 0) :=
  ⟨counts expansions.1 (by decide) (by decide) (by decide) hm hm',
   counts expansions.2 (by decide) (by decide) (by decide) hm hm'⟩

theorem first_excesses :
    (∀ m : ℤ, 0 < m → m < 27 → count left m = count right m) ∧
    count left 27 = 2 ∧ count right 27 = 0 ∧
    count left 28 = 0 ∧ count right 28 = 2 := by
  have h := counts_through_28 (m:=27) (by decide) (by decide)
  have g := counts_through_28 (m:=28) (by decide) (by decide)
  refine ⟨?_,h.1,h.2,g.1,g.2⟩
  intro m hm hm'
  obtain ⟨a,b⟩ := counts_through_28 hm (by omega)
  rw [a,b]
  simp [show m ≠ 27 by omega,show m ≠ 28 by omega]

theorem inequivalent :
    ¬ ∃ Q : Mat, right.adjugate = Qᵀ * left.adjugate * Q := by
  rintro ⟨Q,hQ⟩
  obtain ⟨hp,hl,hr,_⟩ := models
  have hu := Int.isUnit_iff.mpr (adjugate_isometry_det hp.pos hl.1 hr.1 hQ)
  have h := congrFun (count_eq_of_isometry hu hQ) 27
  rw [first_excesses.2.1, first_excesses.2.2.1] at h
  omega

end GrossCrossings.Directional.Axis15
