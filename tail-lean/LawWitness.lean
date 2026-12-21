import LawBuild
import LawFactor
import LawLocal

/-!
# Long axes and the residual short rows

This is a pointwise equivalence after the restrictions p ≡ 1 mod 24
and positive sign at 5. The short rows are the explicit list remaining
in the lower-tail calculation. Their derivation from the original
short-axis profiles is a separate problem.
-/

namespace LowerLaw

def positive (p : ℤ) (q : ℕ) : Prop := ∃ y : ℤ, (q : ℤ) ∣ y^2 + 6*p

def longAxis (x : ℝ) (p : ℤ) : Prop :=
  ∃ d w b u v : ℤ, 300 ≤ d ∧ d = 24*b-w^2 ∧ (1 ≤ w ∧ w ≤ 6) ∧ 6 ≤ b ∧
    (d : ℝ) < (w : ℝ)^2*x ∧ d ∣ p+6*u^2-w*u*v+b*v^2

/-- In the first formula of the tail note the positive sign at 5 is forced.
Here d is the short axis recording the obstruction. -/
def shortRow (x : ℝ) (e : ℕ → Prop) (q d : ℕ) : Prop :=
  e q ∧ d < 300 ∧
    (((q = 13 ∨ q = 37 ∨ q = 61) ∧ d = 3*q ∧ (q : ℝ) < 3*x) ∨
     ((q = 17 ∨ q = 41) ∧
       ((¬ e 7 ∧ d = 4*q ∧ (q : ℝ) < x) ∨ (e 7 ∧ d = 7*q ∧ (q : ℝ) < 25*x/7))) ∨
     (((q = 19 ∧ d = 76) ∨ (q = 43 ∧ e 5 ∧ d = 215)) ∧ (q : ℝ) < 5*x) ∨
     ((q = 23 ∨ q = 47 ∨ q = 71 ∨ q = 167 ∨ q = 191 ∨ q = 239 ∨ q = 263) ∧
        d = q ∧ (q : ℝ) < 25*x))

theorem short_to_small {x : ℝ} {e : ℕ → Prop} {q d : ℕ} (h : shortRow x e q d) :
    small x e q := by
  rcases h with ⟨he, _, ⟨h, _, hlt⟩ | ⟨h, hs⟩ | ⟨h, hlt⟩ | ⟨h, _, hlt⟩⟩
  · exact ⟨by rcases h with rfl | rfl | rfl <;> decide, he, Or.inl ⟨by omega, hlt⟩⟩
  · refine ⟨by rcases h with rfl | rfl <;> decide, he, Or.inr (Or.inl ⟨by omega, ?_⟩)⟩
    rcases hs with ⟨_, _, hlt⟩ | ⟨h7, _, hlt⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨h7,hlt⟩
  · exact ⟨by rcases h with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;> decide,
      he, Or.inr (Or.inr (Or.inl ⟨by omega, hlt⟩))⟩
  · exact ⟨by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num,
      he, Or.inr (Or.inr (Or.inr ⟨by omega, hlt⟩))⟩

theorem long_to_small {p : ℤ} {x : ℝ} (hp : p % 24 = 1) (hx : 0 < x)
    (h : longAxis x p) : ∃ q, small x (positive p) q := by
  obtain ⟨d,w,b,u,v,hd,hD,hw,_,hcut,hc⟩ := h
  obtain ⟨D, hu, hs⟩ := long_to_D hp hd hD hw hcut hc
  exact factor (e := positive p) hx hu hs

private theorem axis23 {p : ℤ} {x : ℝ} {D : ℕ} (hp : p % 24 = 1)
    (hr : D % 24 = 23) (hy : positive p D) (hs : 300 ≤ D)
    (hlt : (D : ℝ) < 25*x) : longAxis x p := by
  obtain ⟨b,u,v,he,hb,h⟩ := build23 hp hr hy hs
  refine ⟨D,5,b,u,v,by exact_mod_cast hs,he,by decide,hb,?_,h⟩
  norm_num
  exact hlt

private theorem coprime_small {q c : ℕ} (hq : q.Prime) (hc : 0 < c) (h : c < q) :
    Nat.Coprime c q :=
  (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hc h)).symm

set_option maxHeartbeats 800000 in
theorem small_to_axis {p : ℤ} {x : ℝ} {q : ℕ} (hp : p % 24 = 1) (h5 : positive p 5)
    (h : small x (positive p) q) : longAxis x p ∨ ∃ d, shortRow x (positive p) q d := by
  rcases h with ⟨hq, hy, ⟨hr,hlt⟩ | ⟨hr,hlt⟩ | ⟨hr,hlt⟩ | ⟨hr,hlt⟩⟩
  · by_cases hs : 300 ≤ 3*q
    · obtain ⟨b,u,v,he,hb,h⟩ := build13 hp hr hy hs
      refine Or.inl ⟨3*(q : ℤ),3,b,u,v,by exact_mod_cast hs,he,by decide,hb,?_,h⟩
      push_cast
      linarith only [hlt]
    · refine Or.inr ⟨3*q, hy, lt_of_not_ge hs, Or.inl ⟨?_,rfl,hlt⟩⟩
      have he : q ≠ 85 := fun e => (by decide : ¬ Nat.Prime 85) (e ▸ hq)
      omega
  · by_cases h7 : positive p 7
    · have hcut : (q : ℝ) < 25*x/7 := by
        rcases hlt with hlt | ⟨_,hlt⟩
        · linarith only [hlt, Nat.cast_nonneg (α := ℝ) q]
        · exact hlt
      by_cases hs : 300 ≤ 7*q
      · have hy' : positive p (7*q) := build_mul (coprime_small hq (by decide) (by omega)) h7 hy
        refine Or.inl (axis23 hp ?_ hy' hs ?_)
        · omega
        · push_cast
          linarith only [hcut]
      · exact Or.inr ⟨7*q, hy, lt_of_not_ge hs,
          Or.inr (Or.inl ⟨by omega, Or.inr ⟨h7,rfl,hcut⟩⟩)⟩
    · have hcut : (q : ℝ) < x := hlt.resolve_right (fun h => h7 h.1)
      by_cases hs : 300 ≤ 4*q
      · obtain ⟨b,u,v,he,hb,h⟩ := build17 hp hr hy hs
        refine Or.inl ⟨4*(q : ℤ),2,b,u,v,by exact_mod_cast hs,he,by decide,hb,?_,h⟩
        push_cast
        linarith only [hcut]
      · have he : q ≠ 65 := fun e => (by decide : ¬ Nat.Prime 65) (e ▸ hq)
        exact Or.inr ⟨4*q, hy, lt_of_not_ge hs,
          Or.inr (Or.inl ⟨by omega, Or.inl ⟨h7,rfl,hcut⟩⟩)⟩
  · by_cases hs : 300 ≤ 5*q
    · have hy' : positive p (5*q) := build_mul (coprime_small hq (by decide) (by omega)) h5 hy
      refine Or.inl (axis23 hp ?_ hy' hs ?_)
      · omega
      · push_cast
        linarith only [hlt]
    · rcases show q = 19 ∨ q = 43 by omega with rfl | rfl
      · exact Or.inr ⟨76, hy, by decide, Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨rfl,rfl⟩,hlt⟩))⟩
      · exact Or.inr ⟨215, hy, by decide, Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨rfl,h5,rfl⟩,hlt⟩))⟩
  · by_cases hs : 300 ≤ q
    · exact Or.inl (axis23 hp hr hy hs hlt)
    · refine Or.inr ⟨q, hy, lt_of_not_ge hs, Or.inr (Or.inr (Or.inr ⟨?_,rfl,hlt⟩))⟩
      by_contra hmiss
      have bad : q = 95 ∨ q = 119 ∨ q = 143 ∨ q = 215 ∨ q = 287 := by omega
      rcases bad with rfl | rfl | rfl | rfl | rfl <;> revert hq <;> norm_num

theorem axes_iff {p : ℤ} {x : ℝ} (hp : p % 24 = 1) (h5 : positive p 5) (hx : 0 < x) :
    (longAxis x p ∨ ∃ q d, shortRow x (positive p) q d) ↔ ∃ q, small x (positive p) q := by
  constructor
  · rintro (h | ⟨q,d,h⟩)
    · exact long_to_small hp hx h
    · exact ⟨q,short_to_small h⟩
  · rintro ⟨q, hq⟩
    rcases small_to_axis hp h5 hq with h | ⟨d,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨q,d,h⟩

end LowerLaw

#print axioms LowerLaw.short_to_small
#print axioms LowerLaw.long_to_small
#print axioms LowerLaw.small_to_axis
#print axioms LowerLaw.axes_iff
