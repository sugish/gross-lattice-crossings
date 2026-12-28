import GrossCrossings.Directional.ThinArcGraph
import GrossCrossings.Directional.ThinArcProduct
import GrossCrossings.Directional.ShortSliceTwin

/-!
# The two dual masses in (TA5) and their insertion in (TA4)

The inputs concern one primitive block and the finite support of its dual
expansion. They do not assert a Poisson formula or a Schwartz-tail bound.
-/

open Finset

noncomputable section

namespace GrossCrossings.Directional.ThinArc

variable {a b u : ℤ} {d k V : ℕ} {J : Finset Vec}

/-- Count the origin as well as all the nonzero congruence points. -/
theorem support_card (hp : ShortSliceTwin.Primitive a b u) (hk : 0 < k)
    (hv : ∀ v ∈ J, height v ≤ V)
    (hm : ∀ v ∈ J, TwinMinima.mem a b u k v) :
    (J.card : ℝ) ≤ 1 + 12 * (V:ℝ)^2 / k + 3 * V := by
  have hk' : 0 < (k:ℤ) := by exact_mod_cast hk
  obtain ⟨L,hl⟩ := TwinMinima.exists_minimum a b u hk'
  have one : (1:ℝ) ≤ L := by
    have := TwinMinima.minimum_pos hl
    exact_mod_cast (show (1:ℤ) ≤ L by omega)
  let P := ShortSliceTwin.points a b u k V
  have hs : J ⊆ insert 0 P := by
    intro v hv'
    by_cases hz : v = 0
    · exact mem_insert.mpr (Or.inl hz)
    refine mem_insert.mpr (Or.inr (ShortSliceTwin.mem_points.mpr ⟨?_,hz,hm v hv'⟩))
    have h := hv v hv'
    simp only [height, max_le_iff] at h
    rw [TwinMinima.size, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
    exact max_le (by exact_mod_cast h.1) (by exact_mod_cast h.2)
  have hc : J.card ≤ P.card + 1 := (card_le_card hs).trans (card_insert_le _ _)
  have hc' : (J.card:ℝ) ≤ P.card + 1 := by exact_mod_cast hc
  have ht : (P.card:ℝ) ≤ 12 * (V:ℝ)^2 / k + 3 * V / L := by
    simpa only [P, Int.cast_natCast] using ShortSliceTwin.single_bound hp hk'
      (Nat.cast_nonneg V) hl
  have hu : (3:ℝ) * V / L ≤ 3 * V := div_le_self (by positivity) one
  linarith only [hc',ht,hu]

/-- No cancellation is used in the first absolute mass. -/
theorem mass_sq (hp : ShortSliceTwin.Primitive a b u) (hk : 0 < k)
    (hv : ∀ v ∈ J, height v ≤ V) (hm : ∀ v ∈ J, TwinMinima.mem a b u k v)
    (B : Vec → ℂ) {A : ℝ} (hA : 0 ≤ A) (hb : ∀ v ∈ J, ‖B v‖ ≤ A) :
    (∑ v ∈ J, ‖B v‖)^2 ≤ ((1 + 12 * (V:ℝ)^2 / k + 3 * V) * A)^2 := by
  apply pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) _ 2
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (support_card hp hk hv hm) hA

private theorem form_abs (a b c : ℤ) {x : Vec} (hv : height x ≤ V) :
    |form a b c x| ≤ (|a| + 2*|b| + |c|) * (V:ℤ)^2 := by
  unfold height at hv
  have hx : |x.1| ≤ V := by rw [← Int.natCast_natAbs]; omega
  have hy : |x.2| ≤ V := by rw [← Int.natCast_natAbs]; omega
  calc
    _ ≤ |a*x.1^2| + |2*b*x.1*x.2| + |c*x.2^2| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ |a| * (V:ℤ)^2 + 2*|b| * V * V + |c| * V^2 := by
      simp only [abs_mul, abs_pow, abs_of_nonneg (by decide : (0:ℤ) ≤ 2)]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx 2) (abs_nonneg _))
        (mul_le_mul (mul_le_mul_of_nonneg_left hx (by positivity)) hy (abs_nonneg _)
          (by positivity)))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy 2) (abs_nonneg _))
    _ = _ := by ring

/-- A shared label forces equal integral form values in the indicated box.
The inverse phase f equals minus one half of M modulo d, so the multiplier
in the congruence is 8 k². No cancellation of k in a residue ring is used. -/
theorem form_eq_of_phase [NeZero d] (f : Vec → ZMod d)
    (hf : ∀ v ∈ J, (k:ℤ)*d ∣ form b (-u) a v + 8*(k:ℤ)^2*(f v).val)
    (hv : ∀ v ∈ J, height v ≤ V)
    (hsmall : 2*(|b| + 2*|u| + |a|)*(V:ℤ)^2 < (k:ℤ)*d)
    {x y : Vec} (hx : x ∈ J) (hy : y ∈ J) (he : f x = f y) :
    form b (-u) a x = form b (-u) a y := by
  have h := dvd_sub (hf x hx) (hf y hy)
  rw [he, add_sub_add_right_eq_sub] at h
  have hh : |form b (-u) a x - form b (-u) a y| < (k:ℤ)*d := by
    refine lt_of_le_of_lt ((abs_sub _ _).trans
      (add_le_add (form_abs b (-u) a (hv x hx)) (form_abs b (-u) a (hv y hy)))) ?_
    rw [abs_neg]
    linarith only [hsmall]
  by_contra hn
  apply hh.not_ge
  apply Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hn))
  rcases abs_choice (form b (-u) a x - form b (-u) a y) with hz|hz
  · rwa [hz]
  · rwa [hz, dvd_neg]

variable [NeZero d]

def collisionBound (V : ℕ) : ℝ :=
  (((Nat.log 2 (2*V) + 1) * (288 * (2*V)^2) : ℕ) : ℝ)

/-- Weighted collision mass for one block. -/
theorem mass_collision
    (hd : (k:ℤ)*d = a*b-u^2) (hk : 0 < k) (hV : 0 < V)
    (hv : ∀ v ∈ J, height v ≤ V)
    (hsmall : 2*(|b| + 2*|u| + |a|)*(V:ℤ)^2 < (k:ℤ)*d)
    (f : Vec → ZMod d)
    (hf : ∀ v ∈ J, (k:ℤ)*d ∣ form b (-u) a v + 8*(k:ℤ)^2*(f v).val)
    (B : Vec → ℂ) {A : ℝ} (hA : 0 ≤ A) (hb : ∀ v ∈ J, ‖B v‖ ≤ A) :
    collisions J f B ≤ collisionBound V * A^2 := by
  let F := (J ×ˢ J).filter fun p => f p.1 = f p.2
  let L := (J ×ˢ J).filter fun p => form b (-u) a p.1 = form b (-u) a p.2
  have hs : F ⊆ L := by
    intro p hp
    obtain ⟨hh, he⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hh
    exact mem_filter.mpr ⟨hh, form_eq_of_phase f hf hv hsmall hx hy he⟩
  have hdet : b*a-(-u)*(-u) ≠ 0 := by
    rw [mul_comm b, neg_mul_neg, ← sq, ← hd]
    exact mul_ne_zero (by exact_mod_cast hk.ne') (by exact_mod_cast NeZero.ne d)
  have hc : (F.card:ℝ) ≤ collisionBound V :=
    Nat.cast_le.mpr ((card_le_card hs).trans (form_count J hdet hV hv))
  calc
    _ = ∑ p ∈ F, ‖B p.1‖ * ‖B p.2‖ := by
      rw [collisions, ← sum_product', ← sum_filter]
    _ ≤ ∑ _p ∈ F, A^2 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
      rw [sq]
      exact mul_le_mul (hb _ hx) (hb _ hy) (norm_nonneg _) hA
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

/-- One complete, finite source estimate for a given block and quotient k.
The two bounds of (TA5) and all completion estimates are conclusions of this
theorem. The truncated dual expansion supplies the label congruence, bound A
and support hypotheses separately. -/
theorem block_source
    (hd : (k:ℤ)*d = a*b-u^2) (hp : ShortSliceTwin.Primitive a b u)
    (hk : 0 < k) (hV : 0 < V)
    (hv : ∀ v ∈ J, height v ≤ V) (hm : ∀ v ∈ J, TwinMinima.mem a b u k v)
    (hsmall : 2*(|b| + 2*|u| + |a|)*(V:ℤ)^2 < (k:ℤ)*d)
    (f : Vec → ZMod d)
    (hf : ∀ v ∈ J, (k:ℤ)*d ∣ form b (-u) a v + 8*(k:ℤ)^2*(f v).val)
    (B : Vec → ℂ) {A : ℝ} (hA : 0 ≤ A) (hb : ∀ v ∈ J, ‖B v‖ ≤ A)
    (S : Finset ℤ) {P : ℕ} (hs : ∀ s ∈ S, s.natAbs ≤ P)
    (Q : ℕ) (W : Finset (ZMod d))
    (hw : ∀ w ∈ W, ∃ s ∈ S, ∃ q ∈ Icc 1 Q, s*w = (q : ZMod d)) :
    (∑ w ∈ W, ‖CrossDual.packet J f B w‖^2) ≤
      (S.card : ℝ) * Q * (collisionBound V * A^2) +
        loss d P * ((P : ℝ) + Q) * ((1 + 12 * (V:ℝ)^2 / k + 3 * V) * A)^2 := by
  refine (source_explicit S hs Q J f B W hw).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (mass_collision hd hk hV hv hsmall f hf B hA hb)
      (by positivity)
  · exact mul_le_mul_of_nonneg_left (mass_sq hp hk hv hm B hA hb)
      (by unfold loss; positivity)

end GrossCrossings.Directional.ThinArc
