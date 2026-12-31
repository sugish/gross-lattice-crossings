import GrossCrossings.Directional.LensPairFold43
import GrossCrossings.Directional.LensPairBefore43
import GrossCrossings.Directional.LensEndFix43
import GrossCrossings.Directional.LensRelativeOrbit43
import GrossCrossings.Directional.LensClearPair43

/-! # Separation and transfer in the first coordinate of a product

All maps are on actual join sublevels. Only the first group acts on
the sheets. The second group leaves the entire deformation invariant. -/

namespace GrossCrossings.Directional.LensPairTransfer43

open LensSphere31 LensNormalize39 LensOrbitFold40 LensProductDomain43 LensRetime43 LensJoinDim41

variable {p N k n s : ℕ} [Fintype (C p)]

theorem separate (hd : k+3 < 4*n) (F : B p N k × unitInterval → E n × ℝ)
    (hc : Continuous F) (hu : ∀ z, normSq (F z) = 1)
    (hi : ∀ b x t, F (right b x,t) = F (x,t)) :
    ∃ H : (B p N k × unitInterval) × unitInterval → E n × ℝ,
      Continuous H ∧ (∀ z, normSq (H z) = 1) ∧ (∀ z, H (z,0) = F z) ∧
      (∀ z, F z = (0,-1) ∨ Alone (C p) F z → ∀ u, H (z,u) = F z) ∧
      (∀ t, Sparse (C p) (fun x => H ((x,t),1))) ∧
      ∀ b x t u, H ((right b x,t),u) = H ((x,t),u) := by
  obtain ⟨a,ha,hclose,hsep,hai⟩ := LensClearPair43.clear hd F hc hi
  obtain ⟨H,hH,hn,h0,hfix,hs,he⟩ := LensRelativeOrbit43.separate (C p) F a hc ha hu hclose hsep
  exact ⟨H,hH,hn,h0,hfix,hs,fun b x t => he (right b x,t) (x,t)
    (fun g => hi b (g • x) t) (hai b x t)⟩

/-- Start with an invariant map supported on the top layer and any
relative contraction upstairs invariant under the second action.
Construct p branches and a relative contraction of their fold
invariant under both actions. No extension above this layer is assumed. -/
theorem transfer (hsk : s < k) (hd : k+3 < 4*n)
    (f : B p N k → E n × ℝ) (hf : Continuous f) (hu : ∀ x, normSq (f x) = 1)
    (hL : ∀ (a : C p) x, f (a • x) = f x) (hR : ∀ b x, f (right b x) = f x)
    (hl : ∀ x, dim x.val.1.val + dim x.val.2.val < k → f x = (0,-1))
    (H : B p N k × unitInterval → E n × ℝ)
    (hH : Continuous H) (hHu : ∀ z, normSq (H z) = 1)
    (hHR : ∀ b x t, H (right b x,t) = H (x,t))
    (hH0 : ∀ x, H (x,0) = f x) (hH1 : ∀ x, H (x,1) = (0,-1))
    (hHl : ∀ x, dim x.val.1.val + dim x.val.2.val ≤ s → ∀ t, H (x,t) = (0,-1)) :
    ∃ T : C p → B p N k × unitInterval → E n × ℝ,
      (∀ i, Continuous (T i)) ∧ (∀ i z, normSq (T i z) = 1) ∧
      (∀ i (a : C p) x t, T i (a • x,t) = T i (x,t)) ∧
      (∀ i b x t, T i (right b x,t) = T i (x,t)) ∧
      (∀ i x, T i (x,0) = f x) ∧
      (∀ i x, f x = (0,-1) → ∀ t, T i (x,t) = (0,-1)) ∧
      (∀ i j, i ≠ j → ∀ x, T i (x,1) = (0,-1) ∨ T j (x,1) = (0,-1)) ∧
      ∃ L : B p N k × unitInterval → E n × ℝ, Continuous L ∧
        (∀ z, normSq (L z) = 1) ∧
        (∀ (a : C p) x t, L (a • x,t) = L (x,t)) ∧
        (∀ b x t, L (right b x,t) = L (x,t)) ∧
        (∀ x, L (x,0) = (0,-1) + ∑ i, (T i (x,1) - (0,-1))) ∧
        (∀ x, L (x,1) = (0,-1)) ∧
        ∀ x, dim x.val.1.val + dim x.val.2.val ≤ s → ∀ t, L (x,t) = (0,-1) := by
  obtain ⟨T,hT,hTu,hT0,hTs,hTe,hTd,_,_⟩ :=
    LensCopies43.exists_copies (C p) (by omega) f hf hu
  obtain ⟨D,hD,hdv,hDR,hstart,hfold,hend,hlow⟩ :=
    LensPairBefore43.before hsk f hf hu hL hR hl H hH hHu hHR hH0 hH1 hHl T hT hTu hT0 hTs hTe hTd
  obtain ⟨A,hA,hv,_,hfix,hsp,hR'⟩ := separate hd D hD hdv hDR
  let V (z : B p N k × unitInterval) := A (z,1)
  obtain ⟨hV,hvu,h0,h1,he,hs⟩ :=
    LensEndFix43.ends (C p) hA hv hfix hsp (fun x a b h => hstart a b h x)
      (fun _ _ _ _ => .inl (hend _))
  have hV0 (x : B p N k) : fold (C p) (fun y => V (y,0)) x =
      (0,-1) + ∑ i, (T i (x,1) - (0,-1)) := by
    simp only [fold,V,h0]
    exact hfold x
  exact ⟨T,hT,hTu,fun i a x => hTe i x _ (hL a x).symm,
    fun i b x => hTe i x _ (hR b x).symm,hT0,hTs,hTd,
    LensPairFold43.lift (s := s) hV hvu (fun b x t => hR' b x t 1) hs
      (fun x => (h1 x).trans (hend x)) (fun x hx t => he (x,t) (hlow x hx t)) hV0⟩

#print axioms separate
#print axioms transfer
end GrossCrossings.Directional.LensPairTransfer43
