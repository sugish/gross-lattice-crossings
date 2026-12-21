import GrossCrossings.Directional.LawSymbolChange
import GrossCrossings.Directional.LawCommonSpan
import GrossCrossings.Directional.LawShortLabels

/-!
# Short-axis witnesses inside a common rational span

The adjacent marked planes have determinants 4kp and 4k'p.
It suffices to represent k'/k by the norm from the quadratic
algebra on the common axis. The factor 4p cancels.
-/

open Matrix
namespace GrossCrossings.Directional.LongAxis
open GrossBridge GrossModel OrderSubring

private theorem short_unit {p : ℕ} {d : ℤ} (hp : p.Prime) (hs : 1468408 ≤ p)
    (hd : 3 ≤ d) (hd' : d < 300) :
    Nat.Coprime ((p:ℤ)%d).toNat d.toNat := by
  have he : ((p:ℤ)%d).toNat = p%d.toNat := by
    rw [← Int.toNat_natCast (p%d.toNat), Int.natCast_emod,
      Int.toNat_of_nonneg (by omega : 0 ≤ d)]
  have hn : ¬ p ∣ d.toNat := fun h =>
    (show d.toNat < p by omega).not_ge (Nat.le_of_dvd (by omega) h)
  rw [he]
  change Nat.gcd (p%d.toNat) d.toNat = 1
  rw [← Nat.gcd_rec]
  exact (hp.coprime_iff_not_dvd.mpr hn).symm

theorem short_marked_plane {p : ℕ} {d r : ℤ} {M : Mat} {A : ShortLabel}
    (ha : A ∈ labels r d) (hM : Admissible p M) (h : M = complete p d A) :
    0 < A.1 ∧ M.adjugate 2 2 = d ∧
      M.adjugate 2 2 * M.adjugate 1 1 - M.adjugate 2 1 ^ 2 = 4*A.1*(p:ℤ) := by
  obtain ⟨k,W,b,v,u⟩ := A
  obtain ⟨he,hk,_⟩ := (show fits r d (k,W,b,v,u) from ha.2)
  subst M
  have hdet := hM.1
  refine ⟨hk,?_⟩
  simp only [complete,polar,adjugate_fin_three,det_fin_three,Matrix.cons_val,
    Matrix.of_apply] at hdet ⊢
  exact ⟨by linarith only [he],by linarith only [congrArg (fun z : ℤ => 2*k*z) hdet]⟩

theorem short_span_ratio_gt {p B : ℕ} {x δ : ℝ} (hp : p.Prime) (hs : 1468408 ≤ p)
    (hB : ∀ S : Subring H, Nonempty (TraceBasis p S) →
      maximalMaximum (Algebra.adjoin ℚ (S : Set H)) ≤ B)
    (hnorm : ∀ {d r : ℤ} {A C : ShortLabel}, 3 ≤ d → d < 300 →
      Nat.Coprime (r%d).toNat d.toNat → A ∈ labels (r%d) d → C ∈ labels (r%d) d →
      ∃ X Y : ℚ, (A.1:ℚ)*(X^2+(d:ℚ)*Y^2) = (C.1:ℚ))
    (hl : ShortHit p x δ) :
    1/6+1/(6*x)+δ < (B:ℝ)/p := by
  obtain ⟨d,M,N,J,hd,hd',hm,hn,_,hJ,hbefore,hgt⟩ := hl
  obtain ⟨A,hA,hM⟩ := (models_iff_labels hd hd').mp hm
  obtain ⟨C,hC,hN⟩ := (models_iff_labels hd hd').mp hn
  have h₁ := hm.admissible (by omega)
  have h₂ := hn.admissible (by omega)
  obtain ⟨ha,ha',ha''⟩ := short_marked_plane hA h₁ hM
  obtain ⟨hc,hc',hc''⟩ := short_marked_plane hC h₂ hN
  obtain ⟨X,Y,hXY⟩ := hnorm (r := p) hd hd' (short_unit hp hs hd hd') hA hC
  have hcast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by omega)
  have hcastA : ((4*A.1.toNat*p : ℕ) : ℤ) = 4*A.1*(p:ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg ha.le]
  have hcastC : ((4*C.1.toNat*p : ℕ) : ℤ) = 4*C.1*(p:ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg hc.le]
  have hscl : ((4*A.1.toNat*p : ℕ):ℚ)*(X^2+(d.toNat:ℚ)*Y^2) =
      ((4*C.1.toNat*p : ℕ):ℚ) := by
    have hAq := congrArg (fun z : ℤ => (z:ℚ)) hcastA
    have hCq := congrArg (fun z : ℤ => (z:ℚ)) hcastC
    have hdq := congrArg (fun z : ℤ => (z:ℚ)) hcast
    simp only [Int.cast_natCast] at hAq hCq hdq
    rw [hAq,hCq,hdq]
    push_cast
    linarith only [congrArg (fun z : ℚ => 4*p*z) hXY]
  have hd₀ : 0 < d.toNat := by omega
  have hA₀ : 0 < 4*A.1.toNat*p :=
    Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hp.pos
  have hC₀ : 0 < 4*C.1.toNat*p :=
    Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hp.pos
  have he := symbol_change hd₀ hA₀ hC₀ hscl
  rcases common_span_excess hp hs hB h₁ h₂ hd₀ hA₀ hC₀
      (ha'.trans hcast.symm) (ha''.trans hcastA.symm)
      (hc'.trans hcast.symm) (hc''.trans hcastC.symm) he with
    ⟨Q,hQ⟩ | ⟨n,hn₀,hn₁,hlt⟩
  · have hu := Int.isUnit_iff.mpr (adjugate_isometry_det hp.pos h₁.1 h₂.1 hQ)
    exact (ne_of_lt hgt (congrFun (count_eq_of_isometry hu hQ).symm _)).elim
  · have hle : (J:ℤ) ≤ n := le_of_not_gt fun h => not_le_of_gt hlt (hbefore n hn₀ h)
    exact hJ.trans_le (div_le_div_of_nonneg_right
      (by exact_mod_cast (show J ≤ B by omega)) (Nat.cast_nonneg _))

end GrossCrossings.Directional.LongAxis

#print axioms GrossCrossings.Directional.LongAxis.short_marked_plane
#print axioms GrossCrossings.Directional.LongAxis.short_span_ratio_gt
