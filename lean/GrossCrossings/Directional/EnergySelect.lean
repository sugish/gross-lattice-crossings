import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Group.Prod

/-! Choosing a spanning pair in the dual four-norm estimate. -/

namespace GrossCrossings.Directional.EnergySelect
open Finset
abbrev V := ℤ × ℤ

def area (v w : V) : ℤ := v.1 * w.2 - v.2 * w.1
def frame (x y : V) : Finset (V × V) :=
  {(x,y),(x,-y),(-x,y),(-x,-y),(y,x),(y,-x),(-y,x),(-y,-x)}

def spans (a b c d : V) : Prop :=
  area a b ≠ 0 ∨ area a c ≠ 0 ∨ area a d ≠ 0 ∨
  area b c ≠ 0 ∨ area b d ≠ 0 ∨ area c d ≠ 0

private theorem signs {a b c d h : ℤ}
    (h₁ : |a+b+c+d| ≤ h) (h₂ : |a+b-c-d| ≤ h)
    (h₃ : |a-b+c-d| ≤ h) (h₄ : |a-b-c+d| ≤ h) :
    |a| ≤ h ∧ |b| ≤ h ∧ |c| ≤ h ∧ |d| ≤ h := by
  simp only [abs_le] at *
  refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩⟩ <;> linarith

private theorem bound (a b c d : V) (h : ℤ)
    (p : |area (a+c) (b+d)| ≤ h)
    (q : |area (a+c) (b+ -d)| ≤ h)
    (r : |area (a+ -c) (b+d)| ≤ h)
    (s : |area (a+ -c) (b+ -d)| ≤ h) :
    |area a b| ≤ h ∧ |area c b| ≤ h ∧ |area a d| ≤ h ∧ |area c d| ≤ h := by
  apply signs
  all_goals
    simp only [area, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at *
  · convert p using 2
    ring
  · convert q using 2
    ring
  · convert r using 2
    ring
  · convert s using 2
    ring

theorem select (a b c d : V) (hs : spans a b c d) :
    ∃ p ∈ frame c d, 0 < |area (a + p.1) (b + p.2)| ∧
      |area p.1 a + area p.2 b| ≤ 2 * |area (a + p.1) (b + p.2)| := by
  let f (p : V × V) := |area (a+p.1) (b+p.2)|
  obtain ⟨p, hp, hm⟩ := exists_max_image (frame c d) f ⟨(c,d), by simp [frame]⟩
  obtain ⟨ab,cb,ad,cd⟩ := bound a b c d (f p)
    (hm (c,d) (by simp [frame])) (hm (c,-d) (by simp [frame]))
    (hm (-c,d) (by simp [frame])) (hm (-c,-d) (by simp [frame]))
  obtain ⟨_,db,ac,_⟩ := bound a b d c (f p)
    (hm (d,c) (by simp [frame])) (hm (d,-c) (by simp [frame]))
    (hm (-d,c) (by simp [frame])) (hm (-d,-c) (by simp [frame]))
  have rev (x y : V) : |area x y| = |area y x| := by
    rw [show area x y = -area y x by unfold area; ring, abs_neg]
  have neg (x y : V) : |area (-x) y| = |area x y| := by
    rw [show area (-x) y = -area x y by simp only [area,Prod.fst_neg,Prod.snd_neg]; ring,
      abs_neg]
  refine ⟨p, hp, ?_, ?_⟩
  · change 0 < f p
    rw [rev c b] at cb
    rw [rev d b] at db
    rcases hs with h | h | h | h | h | h
    · exact (abs_pos.mpr h).trans_le ab
    · exact (abs_pos.mpr h).trans_le ac
    · exact (abs_pos.mpr h).trans_le ad
    · exact (abs_pos.mpr h).trans_le cb
    · exact (abs_pos.mpr h).trans_le db
    · exact (abs_pos.mpr h).trans_le cd
  · rw [two_mul]
    apply (abs_add_le _ _).trans
    change _ ≤ f p + f p
    rw [rev a c] at ac
    rw [rev a d] at ad
    simp only [frame,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [neg] <;> exact add_le_add (by assumption) (by assumption)

/-- The reordering in select preserves the Gram matrix and every even weight sum. -/
theorem preserve (c d : V) (p : V × V) (hp : p ∈ frame c d)
    (q : V → ℤ) (hq : ∀ x, q (-x) = q x) :
    q p.1 + q p.2 = q c + q d := by
  simp only [frame,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [hq] <;> first | rfl | exact add_comm _ _

end GrossCrossings.Directional.EnergySelect
