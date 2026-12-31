import GrossCrossings.Directional.LensJoinModel41
import GrossCrossings.Directional.LensFaceProduct40

/-!
# Support witnesses on a pair of joins

A single representative on the low sublevel gives all the slot witnesses
after precomposition. The first extra height condition requires testing
only the layer of height exactly `d`.
-/

noncomputable section
namespace GrossCrossings.Directional.LensJoinSupport41

open LensSphere31 LensFormal40 LensJoinDim41 LensJoinModel41

variable {p N n d w q t : ℕ} [NeZero p] [Fintype (C p)]

def Available (M : Model p N n d w) (x : A₀) (a b c : ℕ) : Prop :=
  ∃ f, M.rep x f ∧ ∀ z ∈ lowSet p N (d+w+1), f z ≠ (0,-1) →
    a ≤ dim z.1 ∧ b ≤ dim z.2 ∧ c ≤ ht z

variable {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}

theorem available (O : Outputs N t hs) (M : Model p N n d w)
    (h : ∀ z, (∑ i, ht (O.atSlot i z)) ≤ t*d+w)
    {x : A₀} {a b c : ℕ} (hv : Available M x a b c) :
    (O.chart M h).available x a b c := by
  obtain ⟨f,hf,hsupp⟩ := hv
  intro i
  refine ⟨f ∘ O.atSlot i, ⟨f,hf,rfl⟩, ?_⟩
  intro z hz hn
  exact hsupp (O.atSlot i z) ⟨O.good i z,hz⟩ hn

namespace Available

variable {M : Model p N n d w} {x : A₀} {a b c : ℕ}

theorem mono {a' b' c' : ℕ} (hv : Available M x a b c)
    (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) : Available M x a' b' c' := by
  obtain ⟨f,hf,hsupp⟩ := hv
  refine ⟨f,hf,fun z hz hn => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hsupp z hz hn
  exact ⟨ha.trans h₁,hb.trans h₂,hc.trans h₃⟩

theorem automatic (M : Model p N n d w) (x : A₀) : Available M x 0 0 d := by
  obtain ⟨f,hf⟩ := M.exists_rep x
  refine ⟨f,hf,fun z hz hn => ⟨Nat.zero_le _,Nat.zero_le _,?_⟩⟩
  exact le_of_not_gt fun h => hn (M.low x f hf z hz.1 h)

theorem left {f : MapTo p N n} (hf : M.rep x f)
    (hl : ∀ z ∈ lowSet p N (d+w+1), dim z.1 < a → f z = (0,-1)) :
    Available M x a 0 a := by
  refine ⟨f,hf,fun z hz hn => ?_⟩
  have ha : a ≤ dim z.1 := le_of_not_gt fun h => hn (hl z hz h)
  exact ⟨ha,Nat.zero_le _,ha.trans (Nat.le_add_right _ _)⟩

theorem right {f : MapTo p N n} (hf : M.rep x f)
    (hr : ∀ z ∈ lowSet p N (d+w+1), dim z.2 < b → f z = (0,-1)) :
    Available M x 0 b b := by
  refine ⟨f,hf,fun z hz hn => ?_⟩
  have hb : b ≤ dim z.2 := le_of_not_gt fun h => hn (hr z hz h)
  exact ⟨Nat.zero_le _,hb,hb.trans (Nat.le_add_left _ _)⟩

theorem extra {f : MapTo p N n} (hf : M.rep x f)
    (he : ∀ z, Good z → ht z = d → f z = (0,-1)) :
    Available M x 0 0 (d+1) := by
  refine ⟨f,hf,fun z hz hn => ⟨Nat.zero_le _,Nat.zero_le _,?_⟩⟩
  have hd : d ≤ ht z := le_of_not_gt fun h => hn (M.low x f hf z hz.1 h)
  exact Nat.succ_le_of_lt (lt_of_le_of_ne hd fun h => hn (he z hz.1 h.symm))

theorem zero (h0 : M.rep 0 (fun _ => (0,-1))) : Available M 0 a b c :=
  ⟨_,h0,fun _ _ hn => (hn rfl).elim⟩

theorem all_zsmul (h0 : M.rep 0 (fun _ => (0,-1)))
    (h : ∀ k : ℤ, k ≠ 0 → Available M (k • x) a b c) (k : ℤ) :
    Available M (k • x) a b c := by
  by_cases hk : k = 0
  · rw [hk,zero_smul]
    exact zero h0
  · exact h k hk

end Available

#print axioms available
#print axioms Available.extra
#print axioms Available.all_zsmul

end GrossCrossings.Directional.LensJoinSupport41
