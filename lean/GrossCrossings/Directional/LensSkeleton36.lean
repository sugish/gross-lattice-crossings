import GrossCrossings.Directional.LensPad36
import GrossCrossings.Directional.LensCancel36
import GrossCrossings.Directional.LensTwist36
import GrossCrossings.Directional.LensRectFrame36
import Mathlib.Tactic.Ring

/-!
# A geometric frame at arbitrarily large skeletal cutoffs

Choose c = t p and t congruent to one modulo p. On the c-dimensional
complex coordinate sphere the weight-t character of the order-c group
has period p. After cancellation restrict the frame to the order-p subgroup.
-/

namespace GrossCrossings.Directional.LensSkeleton36

open LensRep33 LensSphere31 LensRectFrame36

private theorem unstabilize {c P t : ℕ} [NeZero c] {J : Type} [Fintype J]
    (hc : c ≤ P)
    (h : Rel c (Sum.elim (fun _ : Fin P => 0) (fun _ : J => 0))
      (Sum.elim (fun _ : Fin P => t) (fun _ : J => 0))) :
    LensCancel36.Frame c P t := by
  apply LensCancel36.frame hc (Nat.le_add_right P (Fintype.card J))
  obtain ⟨U, hU, he⟩ := h
  let e : (Fin P ⊕ J) ≃ Fin (P + Fintype.card J) :=
    (Equiv.sumCongr (Equiv.refl (Fin P)) (Fintype.equivFin J)).trans finSumFinEquiv
  let A := LinearEquiv.funCongrLeft ℂ ℂ e
  have hA : Continuous A := continuous_pi fun i => continuous_apply (e i)
  have hB : Continuous A.symm := continuous_pi fun i => continuous_apply (e.symm i)
  refine ⟨fun x => (A.trans (U x)).trans A.symm,
    hB.comp (hU.comp (continuous_fst.prodMk (hA.comp continuous_snd))), ?_⟩
  intro a x v i
  have htriv : act (Sum.elim (fun _ : Fin P => 0) (fun _ : J => 0)) (a.val : ℂ) (A v) =
      A v := by
    funext j
    cases j <;> simp [act]
  have hscalar := he a x (A v)
  rw [htriv] at hscalar
  change U (a • x) (A v) (e.symm i) =
    if i.val < P then (a.val : ℂ)^t * U x (A v) (e.symm i) else U x (A v) (e.symm i)
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [e.symm_apply_apply, hscalar]
  cases j with
  | inl j => simp [act, e, j.isLt]
  | inr j => simp [act, e]

/-- Restrict an arbitrary weight congruent to one to the prime subgroup. -/
theorem restrict {p c t P : ℕ} [NeZero p] [NeZero c]
    (he : t*p = c) (hw : ∃ k : ℕ, t = 1 + p*k)
    (h : LensCancel36.Frame c P t) : ScalarFrame p c P := by
  obtain ⟨ρ, hρ, hi, hr⟩ := h
  refine ⟨ρ, hρ, hi, ?_⟩
  intro a x v
  have ha : (a.val : ℂ)^p = 1 := (mem_rootsOfUnity' p a.val).mp a.property
  let z : C c := ⟨a.val, (mem_rootsOfUnity' c a.val).mpr (by
    rw [← he, Nat.mul_comm, pow_mul, ha, one_pow])⟩
  have hz : (z.val : ℂ)^t = (a.val : ℂ) := by
    obtain ⟨k,hk⟩ := hw
    change (a.val : ℂ)^t = _
    rw [hk, pow_add, pow_one, pow_mul, ha, one_pow, mul_one]
  exact (hr z x v).trans (by rw [hz])

def stride (p k : ℕ) : ℕ := 1 + p^2*k
def size (p k : ℕ) : ℕ := 1 + stride p k * (p-1)

theorem size_eq {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (1+p*(k*(p-1)))*p = size p k := by
  unfold size stride
  calc
    _ = p + p^2*k*(p-1) := by ring
    _ = _ := by rw [add_mul, one_mul]; have := hp.two_le; omega

theorem block {p : ℕ} [NeZero p] (hp : p.Prime) (ho : Odd p) (k : ℕ) :
    ScalarFrame p (size p k) (p ^ stride p k) := by
  let t := 1+p*(k*(p-1))
  have ht : t*p = size p k := size_eq hp k
  have hc : Odd (size p k) := by
    rw [← ht]
    apply Odd.mul _ ho
    obtain ⟨s,hs⟩ := ho
    refine ⟨p*(k*s), ?_⟩
    unfold t
    rw [show p-1 = 2*s by omega]
    ring
  let : NeZero (size p k) := ⟨by unfold size; omega⟩
  have hle : size p k ≤ p ^ stride p k := by
    unfold size
    induction stride p k with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, pow_succ]
      have hid : p^i*p = p^i + p^i*(p-1) := by
        conv => lhs; rhs; rw [← Nat.succ_pred_eq_of_pos hp.pos]
        rw [Nat.mul_succ, Nat.add_comm]
        rfl
      have hle := Nat.le_mul_of_pos_left (p-1) (Nat.pow_pos hp.pos (n:=i))
      omega
  obtain ⟨J, hJ, h⟩ := LensPad36.stabilize
    (LensTwist36.realize (b := stride p k) hp hc rfl ht)
  exact restrict ht ⟨k*(p-1),rfl⟩ (unstabilize hle h)

theorem rectangle {p : ℕ} [NeZero p] (hp : p.Prime) (ho : Odd p) (k : ℕ) :
    Rect p (size p k) (p ^ stride p k) := rect (block hp ho k)

end GrossCrossings.Directional.LensSkeleton36
