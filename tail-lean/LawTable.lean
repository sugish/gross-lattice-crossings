import LawTableCore

/-!
# Exact reduction of the 247 finite conditions and all long axes

The theorem table_iff assumes the explicit row list through tableHit.
It checks the arithmetic after the profile enumeration. In particular
x = 20 is excluded because the obstruction from axis 160 is strict.
-/

namespace LowerLaw
namespace Table

theorem short_to_hit {x : ℝ} {e : ℕ → Prop} {q d : ℕ} (h : shortRow x e q d) :
    Hit x 1 e := by
  rcases h with ⟨he, _, ⟨h, _, hlt⟩ | ⟨h, hs⟩ | ⟨h, hlt⟩ | ⟨h, _, hlt⟩⟩
  · refine ⟨⟨3*q,q,3,[q],[]⟩,?_,?_⟩
    · rcases h with rfl | rfl | rfl <;> decide +kernel
    · simpa [Fires,he] using hlt
  · rcases hs with ⟨_, _, hlt⟩ | ⟨h7, _, hlt⟩
    · refine ⟨⟨4*q,q,1,[q],[]⟩,?_,?_⟩
      · rcases h with rfl | rfl <;> decide +kernel
      · simpa [Fires,he] using hlt
    · refine ⟨⟨7*q,7*q,25,[7,q],[]⟩,?_,?_⟩
      · rcases h with rfl | rfl <;> decide +kernel
      · norm_num [Fires,h7,he]
        linarith only [hlt]
  · rcases h with ⟨rfl,_⟩ | ⟨rfl,h5,_⟩
    · exact ⟨⟨76,19,5,[19],[]⟩, by decide +kernel, by simpa [Fires,he] using hlt⟩
    · exact ⟨⟨215,43,5,[5,43],[]⟩, by decide +kernel, by simpa [Fires,h5,he] using hlt⟩
  · refine ⟨⟨q,q,25,[q],[]⟩,?_,?_⟩
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · simpa [Fires,he] using hlt

private theorem make17 {x : ℝ} {e : ℕ → Prop} (q : ℕ) (hq : q = 17 ∨ q = 41)
    (he : e q) (h : (q : ℝ) < x ∨ (e 7 ∧ (q : ℝ) < 25*x/7)) :
    ∃ n d, shortRow x e n d := by
  by_cases h7 : e 7
  · have hlt : (q : ℝ) < 25*x/7 := by
      rcases h with h | ⟨_,h⟩
      · linarith only [h, Nat.cast_nonneg (α := ℝ) q]
      · exact h
    exact ⟨q,7*q,he,by omega,Or.inr (Or.inl ⟨hq,Or.inr ⟨h7,rfl,hlt⟩⟩)⟩
  · have hlt : (q : ℝ) < x := h.resolve_right (fun h => h7 h.1)
    exact ⟨q,4*q,he,by omega,Or.inr (Or.inl ⟨hq,Or.inl ⟨h7,rfl,hlt⟩⟩)⟩

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4000 in
theorem hit_to_short {x : ℝ} {e : ℕ → Prop} (hx : 20 < x)
    (hf : ∀ q ∈ ({5,7,11,31,59,79} : Finset ℕ), q ≠ 7 → e q)
    (hit : Hit x 1 e) : ∃ q d, shortRow x e q d := by
  have h5 : e 5 := hf 5 (by decide) (by decide)
  have h11 : e 11 := hf 11 (by decide) (by decide)
  have h31 : e 31 := hf 31 (by decide) (by decide)
  have h59 : e 59 := hf 59 (by decide) (by decide)
  have h79 : e 79 := hf 79 (by decide) (by decide)
  obtain ⟨r,hr,h⟩ := hit
  change r ∈ rows1 at hr
  simp only [rows1, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Fires,h5,h11,h31,h59,h79] at h
  · exact ⟨23,23,by norm_num [shortRow,h.1]; linarith only [h.2]⟩
  · exact ⟨13,39,by norm_num [shortRow,h.1]; linarith only [h.2]⟩
  · exact ⟨47,47,by norm_num [shortRow,h.1]; linarith only [h.2]⟩
  · exact make17 17 (by decide) h.1 (Or.inl (by norm_num; linarith only [h.2]))
  · exact ⟨71,71,by norm_num [shortRow,h.1]; linarith only [h.2]⟩
  · exact ⟨19,76,by norm_num [shortRow,h.1]; linarith only [h.2]⟩
  · exact ⟨19,76,by norm_num [shortRow,h.1]; linarith only [h.2]⟩
  · exact ⟨13,39,by norm_num [shortRow,h.1]; linarith only [h.2,hx]⟩
  · exact ⟨37,111,by norm_num [shortRow,h.1]; linarith only [h.2]⟩
  · exact make17 17 (by decide) h.1.2 (Or.inr ⟨h.1.1,by norm_num; linarith only [h.2]⟩)
  · exact ⟨13,39,by norm_num [shortRow,h.1]; linarith only [hx]⟩
  · exact ⟨19,76,by norm_num [shortRow,h.1]; linarith only [h.2,hx]⟩
  · exact make17 41 (by decide) h.1 (Or.inl (by norm_num; linarith only [h.2]))
  · exact ⟨167,167,by norm_num [shortRow,h.1]; linarith only [h.2]⟩
  · exact ⟨61,183,by norm_num [shortRow,h.1]; linarith only [h.2]⟩
  · exact ⟨191,191,by norm_num [shortRow,h.1]; linarith only [h.2]⟩
  · exact ⟨43,215,by norm_num [shortRow,h.1,h5]; linarith only [h.2]⟩
  · exact ⟨19,76,by norm_num [shortRow,h.1]; linarith only [h.2,hx]⟩
  · exact ⟨239,239,by norm_num [shortRow,h.1]; linarith only [h.2]⟩
  · exact make17 17 (by decide) h.1 (Or.inl (by norm_num; linarith only [h.2]))
  · exact ⟨13,39,by norm_num [shortRow,h.1]; linarith only [hx]⟩
  · exact ⟨263,263,by norm_num [shortRow,h.1]; linarith only [h.2]⟩
  · exact make17 41 (by decide) h.1.2 (Or.inr ⟨h.1.1,by norm_num; linarith only [h.2]⟩)
  · exact ⟨37,111,by norm_num [shortRow,h.1]; linarith only [h.2,hx]⟩

theorem residual_iff {x : ℝ} {e : ℕ → Prop} (hx : 20 < x)
    (hf : ∀ q ∈ ({5,7,11,31,59,79} : Finset ℕ), q ≠ 7 → e q) :
    Hit x 1 e ↔ ∃ q d, shortRow x e q d := by
  refine ⟨hit_to_short hx hf, ?_⟩
  rintro ⟨_,_,h⟩
  exact short_to_hit h

end Table

theorem table_iff {p : ℤ} {x : ℝ} (hu : p % 2 ≠ 0) (ht : p % 3 ≠ 0) (hx : 20 < x) :
    (¬tableHit p x ∧ ¬longAxis x p) ↔
    (p%24=1 ∧ (∀ q ∈ ({5,7,11,31,59,79}:Finset ℕ), q ≠ 7 → positive p q) ∧
      ¬ ∃ q, small x (positive p) q) := by
  have hx0 : 0 < x := by linarith only [hx]
  constructor
  · rintro ⟨hs,hl⟩
    obtain ⟨hp,hf,_⟩ := forced hu ht hx hs hl
    refine ⟨hp,hf,?_⟩
    rw [← axes_iff hp (hf 5 (by decide) (by decide)) hx0, ← Table.residual_iff hx hf]
    simpa [tableHit,hp] using show ¬ (longAxis x p ∨ tableHit p x) from not_or.mpr ⟨hl,hs⟩
  · rintro ⟨hp,hf,h⟩
    rw [← axes_iff hp (hf 5 (by decide) (by decide)) hx0, ← Table.residual_iff hx hf] at h
    obtain ⟨hl,hs⟩ := not_or.mp h
    exact ⟨by simpa [tableHit,hp] using hs,hl⟩

end LowerLaw

#print axioms LowerLaw.Table.residual_iff
#print axioms LowerLaw.table_iff
