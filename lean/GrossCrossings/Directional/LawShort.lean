import GrossCrossings.Directional.LawAxisUpper
import GrossCrossings.Directional.PrimitiveAxisRelated

/-!
# Reduction of the short-axis case to two marked models

The first positive difference lies beyond the axis itself. Hence the
right member also represents the axis primitively. Both members can
then be reduced with the same axis d. The resulting test uses only
ordinary integer coordinates and primitive shell counts.
-/

open Matrix
namespace GrossCrossings.Directional.LongAxis
open WitnessBridge

/-- A marked polar matrix in the centered range at a specified axis.
The determinant equation determines c once the other data are fixed. -/
def ShortModel (p : ℕ) (d : ℤ) (M : Mat) : Prop :=
  ∃ c k W b v u : ℤ, M = polar c k W b v u ∧ d = 4*k*b-W^2 ∧
    0 < k ∧ k ≤ b ∧ 0 ≤ W ∧ W ≤ k ∧
    0 ≤ W*v-2*k*u ∧ 2*(W*v-2*k*u) ≤ d ∧
    4*(W*u-2*b*v)^2 ≤ d^2 ∧ d*c = (p:ℤ)+k*u^2-W*u*v+b*v^2

/-- No occurrence of the global maximum enters this test. -/
def ShortHit (p : ℕ) (x δ : ℝ) : Prop :=
  ∃ (d : ℤ) (M N : Mat) (H : ℕ), 3 ≤ d ∧ d < 300 ∧
    ShortModel p d M ∧ ShortModel p d N ∧ 2*H < p ∧
    1/6+1/(6*x)+δ < (H:ℝ)/p ∧
    Before M N H ∧ count N H < count M H

variable {p : ℕ} {d : ℤ} {M N : Mat} {x δ : ℝ}

private theorem polar_adm {c k W b v u : ℤ} (hk : 0 < k)
    (hd : 0 < 4*k*b-W^2) (hm : (polar c k W b v u).det = 2*(p:ℤ)) :
    Admissible p (polar c k W b v u) := by
  refine ⟨hm,⟨c,k,W,b,v,u,rfl⟩,Or.inl ⟨?_,?_⟩⟩
  · change 0 < 2*k
    omega
  · simp only [polar,adjugate_fin_three,Matrix.of_apply,Matrix.cons_val]
    linarith only [hd]

theorem ShortModel.admissible (a : ShortModel p d M) (hd : 0 < d) :
    Admissible p M := by
  obtain ⟨c,k,W,b,v,u,rfl,rfl,hk,_,_,_,_,_,_,hc⟩ := a
  apply polar_adm hk hd
  simp only [polar,det_fin_three,Matrix.cons_val,Matrix.of_apply]
  linarith only [hc]

/-- Normalize a matrix along a chosen primitive representation without
changing any primitive counts. -/
theorem normalize_short (hp : 0 < p) (hd : 0 < d) (hn : Admissible p N)
    (ho : occurs N d) :
    ∃ N' : Mat, ShortModel p d N' ∧ count N' = count N := by
  obtain ⟨c,k,W,b,v,u,hdet,hr,hk,he⟩ := Related.primitiveAxis hp hn ho
  obtain ⟨C,K,T,B,V,U,hdet',hr',he',hK,hB,hT,hT',ht,ht',ha⟩ :=
    Related.reduced_axis_polar hdet hr hk he hd
  refine ⟨_,⟨C,K,T,B,V,U,rfl,he',hK,hB,hT,hT',ht,ht',ha,?_⟩,hr'.count⟩
  rw [he']
  simp only [polar,det_fin_three,Matrix.cons_val,Matrix.of_apply] at hdet'
  linarith only [hdet']

/-- A late maximum at a short axis gives a pair of short models. The
strict comparison forces the axis to be represented on both sides. -/
theorem ShortMaximum.hit (a : ShortMaximum p)
    (hp : p.Prime) (hlarge : 138240 ≤ p) (hx : 0 < x) (hδ : 0 < δ)
    (hh : 1/6+1/(6*x)+δ < primeRatio matrixMaximum p) : ShortHit p x δ := by
  obtain ⟨N,c,k,W,b,v,u,hn,hdet,hk,_,_,hd,hd',_,_,_,_,hbefore,hgt⟩ := a
  let d := 4*k*b-W^2
  let M := polar c k W b v u
  have hd₀ : 0 < d := by dsimp [d]; omega
  have hm : Admissible p M := polar_adm hk hd₀ hdet
  have hlate : p < 6*matrixMaximum p := by
    have h : 1/6 < (matrixMaximum p:ℝ)/p :=
      lt_trans (lt_add_of_pos_right _ (by positivity)) ((lt_add_of_pos_right _ hδ).trans hh)
    have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
    exact_mod_cast (show (p:ℝ) < 6*matrixMaximum p by
      linarith only [(lt_div_iff₀ hp').mp h])
  have hv : WitnessBridge.norm M (0,0,1) = d := by
    have hx' : M.adjugate 2 2 = d := by
      simp only [M,d,polar,adjugate_fin_three,Matrix.cons_val,Matrix.of_apply]
      ring
    simpa [WitnessBridge.norm,Glue.value] using hx'
  have hprim : sixPrimitive (0,0,1) := by simp [sixPrimitive]
  have hright : occurs N d := by
    by_contra ho
    have h := hbefore.by_missing (fun n _ => shell_finite hp.pos hm n) hd₀ hprim hv ho
    dsimp only [d] at h
    omega
  obtain ⟨M',hm',hleft⟩ := normalize_short hp.pos hd₀ hm ⟨(0,0,1),hprim,hv⟩
  obtain ⟨N',hn',hright'⟩ := normalize_short hp.pos hd₀ hn hright
  refine ⟨d,M',N',matrixMaximum p,hd,hd',hm',hn',?_,hh,?_,?_⟩
  · have := matrix_half hp hlarge
    obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
    omega
  · unfold Before
    rw [hleft,hright']
    exact hbefore
  · rw [hleft,hright']
    exact hgt

/-- Any pair passing the marked test forces the observed maximum above
the threshold, by the unconditional covering theorem. -/
theorem ShortHit.exceeds (a : ShortHit p x δ)
    (hp : p.Prime) (hlarge : 138240 ≤ p) :
    1/6+1/(6*x)+δ < primeRatio matrixMaximum p := by
  obtain ⟨d,M,N,H,hd,_,hm,hn,_,hh,hbefore,hgt⟩ := a
  rcases (matrix_cover hp hlarge).covers hp.pos M N
      (hm.admissible (by omega)) (hn.admissible (by omega)) with
      ⟨_,h⟩ | ⟨n,hn₀,hn₁,he⟩
  · exact (ne_of_lt hgt (congrFun h.symm _)).elim
  have hle : (H:ℤ) ≤ n := le_of_not_gt (fun h => not_lt_of_ge (hbefore n hn₀ h) he)
  exact hh.trans_le (div_le_div_of_nonneg_right
    (by exact_mod_cast (show H ≤ matrixMaximum p by omega)) (Nat.cast_nonneg _))

end GrossCrossings.Directional.LongAxis

#print axioms GrossCrossings.Directional.LongAxis.ShortMaximum.hit
#print axioms GrossCrossings.Directional.LongAxis.ShortHit.exceeds
