import GrossCrossings.Directional.FiveIncidence
import GrossCrossings.Directional.WindowCircuit
import Mathlib.Analysis.Matrix.Order

/-! # Sharp determinant budgets for the five short-line configurations

For each list of representatives we compute both a primal contact matrix
and a positive weighted trace certificate. Bounds hold for all real Gram
matrices, not only for rational test inputs.
-/
namespace GrossCrossings.Directional.FiveContact

open Five Five.Shape Matrix
open scoped MatrixOrder

noncomputable section

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def col (v : Vec) : Fin 3 → ℝ := ![(v.1:ℝ),(v.2.1:ℝ),(v.2.2:ℝ)]

def cost (G : Mat) (v : Vec) : ℝ := col v ⬝ᵥ (G *ᵥ col v)

def cutoff : Shape → ℝ
  | B => 1
  | T => 4/3
  | Q => 27/16
  | D => 16/9
  | K => 2

def weights : Shape → List ℝ
  | B => [1,1,1]
  | T => [2/3,2/3,2/3,1]
  | Q => [3/4,3/4,3/4,3/4]
  | D => [2/3,2/3,1/3,2/3,2/3]
  | K => [1/2,1/2,1/2,1/2,1/2,1/2]

def moment : List Vec → List ℝ → Mat
  | v::vs, w::ws => w • vecMulVec (col v) (col v) + moment vs ws
  | _, _ => 0

def dual (s : Shape) := moment (model s) (weights s)

def contact (s : Shape) : Mat :=
  let a : ℝ := match s with
    | B => 0
    | Q => -1/3
    | _ => 1/2
  let b : ℝ := match s with | T => 0 | _ => a
  let c : ℝ := match s with | D => 1/4 | _ => b
  !![1,a,b; a,1,c; b,c,1]

theorem budget (s : Shape) : (model s).length = (weights s).length ∧
    (∀ w ∈ weights s, 0 < w) ∧ (weights s).sum = 3 ∧ 0 < cutoff s := by
  cases s <;> norm_num [model, Five.axes, weights, cutoff]

private theorem dual_aux (G : Mat) (vs : List Vec) (ws : List ℝ)
    (hlen : vs.length = ws.length) (hpos : ∀ w ∈ ws, 0 < w)
    (h : ∀ v ∈ vs, cost G v ≤ 1) :
    (moment vs ws).PosSemidef ∧ (G * moment vs ws).trace ≤ ws.sum := by
  induction vs generalizing ws with
  | nil =>
    simp only [List.length_nil, eq_comm, List.length_eq_zero_iff] at hlen
    subst ws
    simp [moment, PosSemidef.zero]
  | cons v vs ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      have hw := (hpos w (by simp)).le
      obtain ⟨hp,ht⟩ := ih ws (by simpa using hlen)
        (fun _ ha => hpos _ (List.mem_cons_of_mem _ ha))
        (fun _ ha => h _ (List.mem_cons_of_mem _ ha))
      have hv : (vecMulVec (col v) (col v)).PosSemidef := by
        simpa using posSemidef_vecMulVec_self_star (col v)
      refine ⟨(hv.smul hw).add hp, ?_⟩
      rw [moment, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, mul_vecMulVec,
        trace_vecMulVec, smul_eq_mul, List.sum_cons]
      apply add_le_add _ ht
      have hh := mul_le_mul_of_nonneg_left (h v (by simp)) hw
      simpa [cost, dotProduct_comm (col v)] using hh

private theorem last_entry (a b c : ℝ) : ![a,b,c] (2 : Fin 3) = c := rfl

private theorem last_tail (a b c : ℝ) :
    vecCons a (fun i : Fin 2 => vecCons b (fun _ : Fin 1 => c) i) (2 : Fin 3) = c := rfl

set_option maxHeartbeats 2200000 in
theorem dual_det (s : Shape) : (dual s).det = cutoff s := by
  cases s <;> simp only [det_fin_three,dual,model,Five.axes,weights,moment,
    Matrix.add_apply,Matrix.smul_apply,Matrix.zero_apply,vecMulVec_apply,smul_eq_mul] <;>
    norm_num [cutoff,col,e₁,e₂,e₃,last_entry]

set_option maxHeartbeats 2600000 in
theorem dual_contact (s : Shape) : dual s * contact s = 1 := by
  cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [mul_apply,Fin.sum_univ_succ,dual,model,Five.axes,weights,moment,
       Matrix.add_apply,Matrix.smul_apply,Matrix.zero_apply,vecMulVec_apply,smul_eq_mul] <;>
    norm_num [contact,col,e₁,e₂,e₃,Matrix.one_apply,last_entry,last_tail]

theorem touches (s : Shape) : ∀ v ∈ model s, cost (contact s) v = 1 := by
  cases s <;> simp [model,Five.axes] <;>
    norm_num [cost,dotProduct,mulVec,Fin.sum_univ_succ,col,contact,e₁,e₂,e₃]

theorem feasible (s : Shape) :
    (contact s).PosDef ∧ (contact s).det * cutoff s = 1 := by
  obtain ⟨he,hp,_,hc⟩ := budget s
  have hd := (dual_det s).symm ▸ hc
  have hs : (dual s).PosSemidef :=
    (dual_aux (contact s) _ _ he hp (fun v hv => (touches s v hv).le)).1
  have hpd : (dual s).PosDef := hs.posDef_iff_det_ne_zero.mpr (ne_of_gt hd)
  have hi := dual_contact s
  have hh : (dual s)⁻¹ = contact s := by
    have h' := congrArg (fun M => (dual s)⁻¹ * M) hi
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd.ne'),
      Matrix.one_mul,Matrix.mul_one] using h'.symm
  exact ⟨hh ▸ hpd.inv, by rw [← dual_det, mul_comm, ← det_mul, hi, det_one]⟩

theorem upper (s : Shape) (G : Mat) (hg : G.PosSemidef)
    (h : ∀ v ∈ model s, cost G v ≤ 1) :
    G.det * cutoff s ≤ 1 := by
  obtain ⟨he,hp,hs,_⟩ := budget s
  obtain ⟨hm,ht⟩ := dual_aux G _ _ he hp h
  obtain ⟨X,hX,_,hx⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hg.isHermitian (QuasispectrumRestricts.nnreal_of_nonneg hg.nonneg)
  have heq : Xᴴ * X = G := by rw [show Xᴴ = X from hX.star_eq, ← hx]
  have ht' : (X * dual s * Xᴴ).trace ≤ (Fintype.card (Fin 3) : ℝ) * (1:ℝ)^2 := by
    rw [trace_mul_cycle, heq]
    simpa [dual, hs] using ht
  have hi := WindowCircuit.det_le_of_trace (hm.mul_mul_conjTranspose_same X) ht'
  change (X * dual s * Xᴴ).det ≤ _ at hi
  rw [det_mul, det_mul, dual_det] at hi
  rw [← heq,det_mul]
  simpa only [one_pow, mul_comm, mul_assoc, mul_left_comm] using hi

end
end GrossCrossings.Directional.FiveContact
