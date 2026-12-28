import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The two local tests for an occupied block

For a nonzero target c the good singular blocks are exactly c times
outer products of nonzero vectors. Each has precisely two lifts in
odd characteristic. The zero block belongs to the bad set.
-/

namespace GrossCrossings.Directional.OccupiedLocal

open Finset

abbrev Block (K : Type*) := K × K × K

variable {K : Type*} [Field K]

def singular (C : Block K) : Prop := C.1 * C.2.1 = C.2.2 ^ 2

def value (C : Block K) (x y : K) : K :=
  C.2.1 * x ^ 2 - 2 * C.2.2 * x * y + C.1 * y ^ 2

def liftBlock (c : K) (v : K × K) : Block K :=
  (c * v.1 ^ 2, c * v.2 ^ 2, c * v.1 * v.2)

private theorem lift_singular (c : K) (v : K × K) : singular (liftBlock c v) := by
  unfold singular liftBlock
  dsimp
  ring

private theorem lift_value (c : K) (v : K × K) (x y : K) :
    value (liftBlock c v) x y = c * (v.2 * x - v.1 * y) ^ 2 := by
  unfold value liftBlock
  dsimp
  ring

private theorem exists_lift {c : K} (hc : c ≠ 0) {C : Block K}
    (hd : singular C) {x y : K} (hq : value C x y = c) :
    ∃ v : K × K, v ≠ 0 ∧ liftBlock c v = C := by
  rcases C with ⟨a,b,u⟩
  change a * b = u ^ 2 at hd
  change b * x ^ 2 - 2 * u * x * y + a * y ^ 2 = c at hq
  let v : K × K := ((a*y-u*x)/c,(u*y-b*x)/c)
  have hv : liftBlock c v = (a,b,u) := by
    apply Prod.ext
    · change c * ((a*y-u*x)/c) ^ 2 = a
      field_simp
      linear_combination a * hq - x ^ 2 * hd
    · apply Prod.ext
      · change c * ((u*y-b*x)/c) ^ 2 = b
        field_simp
        linear_combination b * hq - y ^ 2 * hd
      · change c * ((a*y-u*x)/c) * ((u*y-b*x)/c) = u
        field_simp
        linear_combination u * hq - (x*y) * hd
  refine ⟨v, ?_, hv⟩
  intro hz
  have h : value (liftBlock c v) x y = c := by rw [hv]; exact hq
  rw [lift_value,hz] at h
  exact hc (by simpa using h.symm)

private theorem zero_of_neg (h2 : (2 : K) ≠ 0) {x : K} (h : -x = x) : x = 0 := by
  have hz : 2 * x = 0 := by linear_combination -h
  exact (mul_eq_zero.mp hz).resolve_left h2

private theorem lift_eq {c : K} (hc : c ≠ 0) (h2 : (2 : K) ≠ 0) (v w : K × K) :
    liftBlock c v = liftBlock c w ↔ v = w ∨ v = -w := by
  rcases v with ⟨x,y⟩
  rcases w with ⟨r,s⟩
  constructor
  · intro he
    simp only [liftBlock, Prod.mk.injEq, mul_assoc, mul_right_inj' hc] at he
    rcases he with ⟨hx,hy,hxy⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with h | h <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with k | k <;> subst x y
    · exact Or.inl rfl
    · simp only [mul_neg] at hxy
      have hs := mul_eq_zero.mp (zero_of_neg h2 hxy)
      rcases hs with rfl | rfl
      · exact Or.inr (by simp)
      · exact Or.inl (by simp)
    · simp only [neg_mul] at hxy
      have hs := mul_eq_zero.mp (zero_of_neg h2 hxy)
      rcases hs with rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)
    · exact Or.inr rfl
  · rintro (h | h) <;> rw [h]
    simp [liftBlock]

variable [Fintype K] [DecidableEq K]

def good (c : K) : Finset (Block K) :=
  (univ.erase (0 : K × K)).image (liftBlock c)

theorem good_iff {c : K} (hc : c ≠ 0) (C : Block K) :
    C ∈ good c ↔ singular C ∧ ∃ x y : K, value C x y = c := by
  simp only [good,mem_image,mem_erase,mem_univ,and_true]
  constructor
  · rintro ⟨⟨r,s⟩,hv,rfl⟩
    refine ⟨lift_singular _ _, ?_⟩
    by_cases hs : s = 0
    · have hr : r ≠ 0 := fun h => hv (by simp [hs,h])
      exact ⟨0,r⁻¹,by simp [lift_value,hr]⟩
    · exact ⟨s⁻¹,0,by simp [lift_value,hs]⟩
  · rintro ⟨hd,x,y,hq⟩
    exact exists_lift hc hd hq

def singularSet (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Finset (Block K) :=
  univ.filter fun C => C.1 * C.2.1 = C.2.2 ^ 2

def bad (c : K) : Finset (Block K) := singularSet K \ good c

theorem mem_singularSet (C : Block K) : C ∈ singularSet K ↔ singular C := by
  simp [singularSet, singular]

theorem bad_iff {c : K} (hc : c ≠ 0) (C : Block K) :
    C ∈ bad c ↔ singular C ∧ ∀ x y : K, value C x y ≠ c := by
  simp [bad, mem_singularSet, good_iff hc]
  tauto

/-- Parameterize a singular block by its first diagonal and mixed entry.
For first diagonal zero, use its other diagonal instead. -/
theorem singular_count (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    (singularSet K).card = Fintype.card K ^ 2 := by
  let f : K × K → Block K := fun v =>
    if v.1 = 0 then (0,v.2,0) else (v.1,v.2^2/v.1,v.2)
  let g : Block K → K × K := fun C =>
    (C.1,if C.1 = 0 then C.2.1 else C.2.2)
  have hgf (v : K × K) : g (f v) = v := by
    rcases v with ⟨a,t⟩
    by_cases ha : a = 0 <;> simp [f,g,ha]
  have he : (univ : Finset (K × K)).card = (singularSet K).card := by
    apply card_bij (fun v _ => f v)
    · rintro ⟨a,t⟩ _
      rw [mem_singularSet]
      by_cases ha : a = 0
      · simp [f,ha,singular]
      · simp [f,ha,singular]
        field_simp
    · intro v _ w _ he
      exact (hgf v).symm.trans ((congrArg g he).trans (hgf w))
    · rintro ⟨a,b,u⟩ hm
      refine ⟨g (a,b,u),mem_univ _,?_⟩
      have h : a * b = u ^ 2 := (mem_singularSet _).mp hm
      by_cases ha : a = 0
      · subst a
        have hu : u = 0 := by simpa using h.symm
        simp [f,g,hu]
      · have hb : u ^ 2 / a = b := (div_eq_iff ha).mpr (by rw [← h,mul_comm])
        simp [f,g,ha,hb]
  simpa [sq] using he.symm

omit [Fintype K] [DecidableEq K] in
private theorem neg_ne {v : K × K} (h2 : (2 : K) ≠ 0) (hv : v ≠ 0) : v ≠ -v := by
  intro h
  apply hv
  exact Prod.ext (zero_of_neg h2 (congrArg Prod.fst h.symm))
    (zero_of_neg h2 (congrArg Prod.snd h.symm))

/-- For every nonzero target, precisely half the nonzero singular blocks
represent it. Clearing two avoids integer division in the formulas. -/
theorem local_counts {c : K} (hc : c ≠ 0) (h2 : (2 : K) ≠ 0) :
    2 * (good c).card + 1 = Fintype.card K ^ 2 ∧
    2 * (bad c).card = Fintype.card K ^ 2 + 1 := by
  let V := univ.erase (0 : K × K)
  have hmap : Set.MapsTo (liftBlock c) (V : Set (K × K)) (good c : Set (Block K)) :=
    fun _ hv => mem_image_of_mem _ hv
  have hf (C : Block K) (hC : C ∈ good c) :
      (V.filter fun v => liftBlock c v = C).card = 2 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hC
    have hn := (mem_erase.mp hv).1
    have hh : (V.filter fun w => liftBlock c w = liftBlock c v) = {v,-v} := by
      ext w
      simp only [V,mem_filter,mem_erase,mem_univ,and_true,lift_eq hc h2,mem_insert,mem_singleton]
      exact and_iff_right_of_imp (by rintro (rfl | rfl) <;> simp [hn])
    rw [hh,card_pair (neg_ne h2 hn)]
  have he : V.card = (good c).card * 2 := by
    rw [card_eq_sum_card_fiberwise hmap]
    exact (sum_congr rfl hf).trans (by simp)
  have hv : V.card + 1 = Fintype.card K ^ 2 := by
    simpa [V,sq] using card_erase_add_one (mem_univ (0 : K × K))
  have hs : good c ⊆ singularSet K := fun C hm =>
    (mem_singularSet C).mpr (((good_iff hc C).mp hm).1)
  rw [bad,card_sdiff_of_subset hs,singular_count]
  omega

end GrossCrossings.Directional.OccupiedLocal
