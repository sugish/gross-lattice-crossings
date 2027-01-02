import GrossCrossings.Directional.LensDirect46LevelSpan
import GrossCrossings.Directional.LensDirect46Bridge

/-! # Contraction of the finite rows

Deleting either end of an integral vector preserves membership in the
mixed relation lattice in degree one lower. Consequently Pascal's rule
propagates vanishing to the next power along the direct binomial family.
-/

namespace GrossCrossings.Directional.LensDirect46

open LensDual46 LensTail46 Submodule

variable {p d Q M a : ℕ}

def offset (ha : a ≤ 1) (l : Fin (d+1)) : Fin (d+1+1) :=
  ⟨l.val + a, by omega⟩

def project (ha : a ≤ 1) (f : Vec (d+1)) : Vec d :=
  fun l => f (offset ha l)

private theorem diff_project (ha : a ≤ 1) (f : Vec (d+1)) (l : Fin (d+1))
    {w n : ℕ} (hl : w*n ≤ l.val) :
    ((diff w)^n) (project ha f) l = ((diff w)^n) f (offset ha l) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ] at hl
    have step (b : ℕ) (g : Vec b) (u : Fin (b+1)) (hu : w ≤ u.val) :
        ((diff w)^(n+1)) g u =
          ((diff w)^n) g u - ((diff w)^n) g (prev u w) := by
      simpa only [Nat.add_sub_cancel] using diff_step (p := w+1) g u (by omega) n
    have he : offset ha (prev l w) = prev (offset ha l) w := by
      apply Fin.ext
      simp only [offset,prev]
      omega
    rw [step d _ l (by omega), step (d+1) f _ (by simp only [offset]; omega),
      ih l (by omega), ih (prev l w) (by simp only [prev]; omega), he]

theorem project_mem (hp : 1 < p) (ha : a ≤ 1) (f : Vec (d+1))
    (hf : f ∈ span ℤ (Set.range (rel p (d+1) (U p)))) :
    project ha f ∈ span ℤ (Set.range (rel p d (U p))) := by
  rw [span_iff_fixed hp] at hf ⊢
  intro k l hl hl'
  have hw : (p-1)*((p-1)*k) ≤ p*(p-1)*k := by
    rw [Nat.mul_assoc p]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  rw [diff_project ha f l (hw.trans hl)]
  exact hf k _ (by simp only [offset]; omega) (by simp only [offset]; omega)

theorem F_pascal (M : ℕ) (hd : d+1 < Q) :
    F d Q (M+1) =
      project (a := 1) le_rfl (F (d+1) Q M) +
      project (a := 0) (by decide) (F (d+1) Q M) := by
  funext l
  change (((M+1).choose (Q-1-l.val)) : ℤ) =
    (M.choose (Q-1-(l.val+1)) : ℤ) + (M.choose (Q-1-(l.val+0)) : ℤ)
  have h := Nat.choose_succ_succ M (Q-1-(l.val+1))
  rw [show (Q-1-(l.val+1)).succ = Q-1-l.val by omega] at h
  simp only [Nat.add_zero, ← Nat.cast_add]
  exact congrArg Nat.cast h

theorem next_mem (hp : 1 < p) (hd : d+1 < Q)
    (hf : F (d+1) Q M ∈ span ℤ (Set.range (rel p (d+1) (U p)))) :
    F d Q (M+1) ∈ span ℤ (Set.range (rel p d (U p))) := by
  rw [F_pascal M hd]
  exact Submodule.add_mem _ (project_mem hp le_rfl _ hf) (project_mem hp (by decide) _ hf)

theorem descend_mem (hp : 1 < p) {b : ℕ} (hb : b ≤ d) (hd : d < Q)
    (hf : F d Q M ∈ span ℤ (Set.range (rel p d (U p)))) :
    F b Q (M+(d-b)) ∈ span ℤ (Set.range (rel p b (U p))) := by
  induction d generalizing M with
  | zero =>
    have : b = 0 := by omega
    subst b
    simpa using hf
  | succ d ih =>
    by_cases he : b = d+1
    · subst b
      simpa using hf
    have hn := next_mem hp hd hf
    rw [show M+(d.succ-b) = M+1+(d-b) by omega]
    exact ih (by omega) (by omega) hn

#print axioms project_mem
#print axioms descend_mem

end GrossCrossings.Directional.LensDirect46
