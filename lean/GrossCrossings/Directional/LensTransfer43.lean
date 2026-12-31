import GrossCrossings.Directional.LensSeparate43
import GrossCrossings.Directional.LensPowerSteps43
import GrossCrossings.Directional.LensBeforeFold43
import GrossCrossings.Directional.LensFoldNull43
import GrossCrossings.Directional.LensCopies43

/-! # Iterated transfer on one finite join

One transfer is witnessed by actual homotopies of the individual
copies and a homotopy out of their fold. The hypotheses contain no
nullhomotopy, general position, addition or extension assumption. -/

namespace GrossCrossings.Directional.LensTransfer43

open LensSphere31 LensJoinDomain43 LensNormalize39 LensOrbitFold40 LensPowerSteps43
open LensJoinDim41 LensFactorLift42

variable {p N k m n s j : ℕ} [Fintype (C p)]

theorem step (hs : s+1 < k) (hkm : k < m) (hkN : k+1 < N) (hd : k+2 < 4*n)
    {f : K p N m → E n × ℝ} (hf : Good k f) :
    ∃ g, Good (k+1) g ∧ Step s f g := by
  obtain ⟨hc,hu,hi,hlo⟩ := hf
  obtain ⟨T,hT,hU,h0,he,heq,hsep,hfc,hfu⟩ :=
    LensCopies43.exists_copies (C p) (by omega) f hc hu
  have hTi (i a : C p) (x : K p N m) (t : unitInterval) :
      T i (translate a x,t) = T i (x,t) := heq i x _ (hi a x).symm t
  have hTl (i : C p) (x : K p N m) (hx : dim x.val.val < k) :=
    he i x (hlo x hx)
  let F (x : K p N m) := (0,-1) + ∑ i, (T i (x,1) - (0,-1))
  have hFi (a : C p) (x : K p N m) : F (translate a x) = F x := by
    simp only [F,hTi]
  obtain ⟨H,hH,hv,hstart,hfold,hend,hlow⟩ :=
    LensBeforeFold43.factor hs hkm hkN hc hu hlo T hT hU hTi h0 hTl hsep
  obtain ⟨D,hD,hdv,hd0,hd1,hfix,hsp⟩ :=
    LensSeparate43.cylinder hd hH hv (fun x i l h => hstart i l h x)
      (fun _ _ _ _ => .inl (hend _))
  have hD0 (x : K p N k) :
      fold (C p) (fun y => D (y,0)) x = F (LensRaiseSmall43.incl hkm.le x) := by
    simp only [fold,hd0]
    exact hfold x
  obtain ⟨L,hL,hLu,hLi,hL0,hL1,hLr⟩ :=
    LensFoldNull43.fold_null (s := s) hD hdv hsp (fun x => (hd1 x).trans (hend x))
      (fun x hx t => hfix (x,t) (hlow x hx t)) hD0
  obtain ⟨g,hgc,hgu,hgi,hgl,hg⟩ :=
    LensRaiseSmall43.raise hkm.le (show s ≤ k by omega) hfc hfu hFi hL hLu hLi hL0 hL1 hLr
  refine ⟨g, ⟨hgc,hgu,hgi,fun x hx => hgl x (Nat.le_of_lt_succ hx)⟩,
    T,hT,hU,hTi,h0,fun i x hx => hTl i x (by omega),
    fun x i l h => hsep i l h x,hg⟩

/-- Exactly j transfers raise the first possible support dimension by j.
The same s-skeleton remains fixed in every copy and every folded homotopy. -/
theorem powers (hs : s+1 < k) (hk : k ≤ m) (hj : j ≤ m-k)
    (hN : m < N) (hd : m+1 < 4*n)
    {f : K p N m → E n × ℝ} (hf : Good k f) :
    ∃ g, Good (k+j) g ∧ Steps s j f g :=
  iterate (fun _ h₁ h₂ _ h => step h₁ h₂ (by omega) (by omega) h) hs hk hj hf

#print axioms step
#print axioms powers
end GrossCrossings.Directional.LensTransfer43
