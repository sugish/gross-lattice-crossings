import GrossCrossings.Directional.LawPrimitiveTable
import GrossCrossings.Directional.LawRow

/-!
# A finite maximum of first discrepancies for short axes

Take the directed difference of the two tables before forgetting the
second coordinate. Two rows at the same height can differ in their
residue sets. Empty differences and empty label lists contribute zero.
-/

namespace GrossCrossings.Directional.LongAxis

def missingLayers (A B : ShortLabel) (d : ℤ) : Finset ℤ :=
  (projectionTable A d \ projectionTable B d).image Prod.fst

theorem mem_missingLayers {r d m : ℤ} {A B : ShortLabel}
    (hd : 3 ≤ d) (hd' : d < 300) (ha : A ∈ labels r d) (hb : B ∈ labels r d) :
    m ∈ missingLayers A B d ↔ RowDiff A B d m := by
  constructor
  · intro h
    obtain ⟨⟨j,t⟩,hs,he⟩ := Finset.mem_image.mp h
    change j = m at he
    subst j
    obtain ⟨hA,hB⟩ := Finset.mem_sdiff.mp hs
    have ht : t % d = t := by
      obtain ⟨⟨x,y⟩,_,he⟩ := Finset.mem_image.mp hA
      have h2 := (Prod.mk.inj he).2
      rw [← h2, Int.emod_emod]
    obtain ⟨hm,hmd,hr⟩ := (mem_projectionTable (m := m) (T := t) hd hd' ha).mp
      (by rwa [ht])
    refine ⟨hm,hmd,t,hr,fun ht' => hB ?_⟩
    have hu := (mem_projectionTable hd hd' hb).mpr ⟨hm,hmd,ht'⟩
    rwa [ht] at hu
  · rintro ⟨hm,hmd,t,hA,hB⟩
    refine Finset.mem_image.mpr ⟨(m,t % d),Finset.mem_sdiff.mpr ⟨?_,?_⟩,rfl⟩
    · exact (mem_projectionTable hd hd' ha).mpr ⟨hm,hmd,hA⟩
    · exact fun h => hB ((mem_projectionTable hd hd' hb).mp h).2.2

/-- Zero when the left label has no missing primitive residue on the right. -/
def firstValue (A B : ShortLabel) (d : ℤ) : ℕ :=
  if h : (missingLayers A B d).Nonempty then ((missingLayers A B d).min' h).toNat else 0

theorem firstValue_spec {r d : ℤ} {A B : ShortLabel}
    (hd : 3 ≤ d) (hd' : d < 300) (ha : A ∈ labels r d) (hb : B ∈ labels r d)
    (P : ℤ → Prop) (hzero : ¬ P 0) :
    (∃ m, FirstRow A B d m ∧ P m) ↔ P (firstValue A B d : ℤ) := by
  have hs (m : ℤ) := mem_missingLayers (m := m) hd hd' ha hb
  unfold firstValue
  split
  · rename_i h
    let s := missingLayers A B d
    have hf : FirstRow A B d (s.min' h) :=
      ⟨(hs _).mp (s.min'_mem h),fun j hj => s.min'_le j ((hs j).mpr hj)⟩
    rw [Int.toNat_of_nonneg hf.1.1.le]
    constructor
    · rintro ⟨m,hm,hP⟩
      exact (le_antisymm (hm.2 _ hf.1) (hf.2 m hm.1)) ▸ hP
    · exact fun hP => ⟨_,hf,hP⟩
  · rename_i h
    rw [Int.natCast_zero]
    exact ⟨fun ⟨m,hm,_⟩ => (h ⟨m,(hs m).mpr hm.1⟩).elim, fun hP => (hzero hP).elim⟩

private def best (f : ShortLabel → ℕ) : List ShortLabel → ℕ
  | [] => 0
  | a :: l => max (f a) (best f l)

private theorem best_iff (f : ShortLabel → ℕ) (L : List ShortLabel) (P : ℕ → Prop)
    (hzero : ¬ P 0) (hmono : ∀ a b, a ≤ b → P a → P b) :
    (∃ A ∈ L, P (f A)) ↔ P (best f L) := by
  induction L with
  | nil => simp [best, hzero]
  | cons a l ih =>
    rw [List.exists_mem_cons_iff, ih, best]
    constructor
    · exact fun h => h.elim (hmono _ _ (le_max_left _ _)) (hmono _ _ (le_max_right _ _))
    · rcases le_total (f a) (best f l) with h|h
      · rw [max_eq_right h]
        exact Or.inr
      · rw [max_eq_left h]
        exact Or.inl

/-- The largest first missing layer over all ordered pairs, allowing duplicates. -/
def winner (d : ℤ) (L : List ShortLabel) : ℕ :=
  best (fun A => best (fun B => firstValue A B d) L) L

theorem winner_iff {r d : ℤ} {x : ℝ} {L : List ShortLabel}
    (hd : 3 ≤ d) (hd' : d < 300) (hx : 20 < x) (hL : ∀ A, A ∈ L ↔ A ∈ labels (r%d) d) :
    (∃ A ∈ labels (r%d) d, ∃ B ∈ labels (r%d) d, ∃ m,
      FirstRow A B d m ∧ (d:ℝ) < (24*(m:ℝ)-d)*x) ↔
      (d:ℝ) < (24*(winner d L:ℝ)-d)*x := by
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hx₀ : 0 < x := by linarith
  let P := fun n : ℕ => (d:ℝ) < (24*(n:ℝ)-d)*x
  have hzero : ¬ P 0 := by
    simp only [P, Nat.cast_zero, mul_zero, zero_sub, neg_mul]
    exact not_lt.mpr (le_trans (neg_nonpos.mpr (mul_pos hd₀ hx₀).le) hd₀.le)
  have hmono : ∀ a b, a ≤ b → P a → P b := by
    intro a b hab ha
    apply lt_of_lt_of_le ha
    gcongr
  simp_rw [← hL]
  refine Iff.trans ?_ (best_iff (fun A => best (fun B => firstValue A B d) L) L P hzero hmono)
  refine exists_congr fun A => and_congr_right fun ha => ?_
  refine Iff.trans ?_ (best_iff (fun B => firstValue A B d) L P hzero hmono)
  refine exists_congr fun B => and_congr_right fun hb => ?_
  have hz : ¬ ((d:ℝ) < (24*((0:ℤ):ℝ)-d)*x) := by simpa [P] using hzero
  simpa only [P, Int.cast_natCast] using firstValue_spec hd hd' ((hL A).mp ha)
    ((hL B).mp hb) (fun m : ℤ => (d:ℝ) < (24*(m:ℝ)-d)*x) hz

end GrossCrossings.Directional.LongAxis

#print axioms GrossCrossings.Directional.LongAxis.mem_missingLayers
#print axioms GrossCrossings.Directional.LongAxis.firstValue_spec
#print axioms GrossCrossings.Directional.LongAxis.winner_iff
