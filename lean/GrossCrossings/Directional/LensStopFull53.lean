import GrossCrossings.Directional.LensStopThreshold53
import GrossCrossings.Directional.LensStopPowers53

/-! # The sharp upper endpoint also holds for the full power system

The two sides vanish separately in our construction. A general solution
only has to equate them, with the indicated binomial factor.
-/

namespace GrossCrossings.Directional.LensStop53
open Finset LensRelative52 LensContradiction47 LensCartan47 LensTwoCarriesGeneral47
variable {p Q k A : ℕ} {f : ℕ → ℤ}

def Cartan (p Q k : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ a i : ℕ, 1 ≤ a → i+(p-1)*a ≤ width Q k →
    (∑ j ∈ range (a+1), red p f (i+(p-1)*j) *
      ((Q-1-(i+(p-1)*j)).choose j : ZMod p) *
      ((Q-1-width Q k+i+(p-1)*j).choose (a-j) : ZMod p)) =
    (k.choose a : ZMod p) *
    ∑ j ∈ range ((p-1)*a+1), (-1 : ZMod p)^j * red p f (i+j) *
      (((p-1)*a).choose j : ZMod p)

theorem Powers.cartan (hf : Powers p Q k f) : Cartan p Q k f := by
  intro a i ha hi
  obtain ⟨hl,hr⟩ := hf a i ha hi
  rw [hl,hr,mul_zero]

theorem Cartan.rows (hp : p.Prime) (hf : Cartan p Q k f) : Rows p Q k f := by
  constructor
  · intro i hi
    have h := hf 1 i le_rfl (by simpa using hi)
    unfold P1Raw LensLucas47.w
    rw [show Q-1-(p-1)-i = Q-1-(i+(p-1)) by omega]
    simpa [sum_range_succ _ 1] using h
  · intro hi
    have h := hf p 0 hp.one_lt.le (by simpa [mul_comm] using hi)
    simpa [PpRaw, LensLucas47.w, mul_comm p] using h

def System (p Q k : ℕ) : Prop :=
  ∃ f g : ℕ → ℤ, Cartan p Q k f ∧ Cartan p Q k g ∧
    ∀ i < width Q k, Lift p (Q-1) k f g i

theorem System.selected (hp : p.Prime) (h : System p Q k) : Coefficients p Q k := by
  obtain ⟨f,g,hf,hg,hl⟩ := h
  exact ⟨f,g,hf.rows hp,hg.rows hp,hl⟩

theorem solution (hp : p.Prime) (h3 : 3 ≤ p) (hA : 3 ≤ A) (hk : K p A < k) :
    System p (p^A) k := by
  obtain ⟨s,hs,rfl⟩ := parameter hp h3 hA hk
  obtain ⟨g,hg,hl⟩ := construct hp h3 hA s
  have hf := powers hp h3 (size hp h3 hA) (vanish hp h3 hA hs) (scale p A)
  exact ⟨_,g,hf.cartan,(hf.congr hg).cartan,hl⟩

theorem last_full (hp : p.Prime) (h3 : 3 ≤ p) (hA : 3 ≤ A) :
    IsGreatest {k | ¬ System p (p^A) k} (K p A) := by
  refine ⟨fun h => no_coefficients hp h3 hA (h.selected hp), ?_⟩
  exact fun _ h => le_of_not_gt (fun hk => h (solution hp h3 hA hk))

theorem five_full : ¬ System 5 125 221 ∧ ∀ k ≥ 222, System 5 125 k := by
  have hp : Nat.Prime 5 := by decide
  exact ⟨(last_full (A := 3) hp (by decide) le_rfl).1,
    fun _ h => solution (A := 3) hp (by decide) le_rfl h⟩

end GrossCrossings.Directional.LensStop53
