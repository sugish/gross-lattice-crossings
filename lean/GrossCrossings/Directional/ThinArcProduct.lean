import GrossCrossings.Directional.ThinArcInterval
import GrossCrossings.Directional.GapProduct
import Mathlib.Data.Nat.Log

/-!
# Product counts for signed approximation errors

We use the existing positive product estimate twice, once for each residue.
The elementary encoding keeps the signs as two bits. At d even the choice of
a sign for the midpoint is canonical.
-/

open Finset ZMod

noncomputable section

namespace GrossCrossings.Directional.ThinArc

variable {d : ℕ} [NeZero d]

private def code (p : ZMod d × ℤ) : (Bool × Bool) × (ℕ × ℕ) :=
  ((decide ((distance p.1 : ZMod d) = p.1), decide (0 ≤ p.2)), (distance p.1, p.2.natAbs))

private theorem code_injective : Function.Injective (code (d := d)) := by
  rintro ⟨t,s⟩ ⟨v,r⟩ he
  simp only [code, Prod.mk.injEq, decide_eq_decide] at he
  obtain ⟨⟨ht,hs⟩,hm,hn⟩ := he
  refine Prod.ext ?_ ?_
  · by_cases h : (distance t : ZMod d) = t
    · exact h.symm.trans ((congrArg (fun i : ℕ => (i : ZMod d)) hm).trans (ht.mp h))
    · have h' := (cast_distance t).resolve_left h
      have h'' := (cast_distance v).resolve_left (mt ht.mpr h)
      exact neg_injective (h'.symm.trans ((congrArg (fun i : ℕ => (i : ZMod d)) hm).trans h''))
  · dsimp only
    omega

private theorem abs_prod {t n : ZMod d} {s : ℤ} (he : t*s = n) :
    distance t * s.natAbs ≡ n.val [MOD d] ∨ distance t * s.natAbs ≡ (-n).val [MOD d] := by
  have hs : (s.natAbs : ZMod d) = s ∨ (s.natAbs : ZMod d) = -s := by
    rw [← Int.cast_natCast (R := ZMod d), Int.natCast_natAbs]
    rcases le_total 0 s with h | h
    · exact Or.inl (by rw [abs_of_nonneg h])
    · exact Or.inr (by rw [abs_of_nonpos h, Int.cast_neg])
  simp only [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
  rcases cast_distance t with ht | ht <;> rcases hs with hs | hs <;>
    simp [ht, hs, he]

/-- The weight-free product count in a rectangle. The bound uses an explicit
upper bound B on the divisor count up to the largest possible product. -/
theorem fibre_count (S : Finset ℤ) {P : ℕ} (hs : ∀ s ∈ S, s.natAbs ≤ P)
    (n : ZMod d) (hn : n ≠ 0) (F : Finset (ZMod d))
    {M : ℕ} (hf : ∀ t ∈ F, 1 ≤ distance t ∧ distance t ≤ M)
    {B : ℕ} (hb : ∀ m ∈ Icc 1 (M*P), m.divisors.card ≤ B) :
    (∑ t ∈ F, (fibre S t n).card) ≤ 8 * ((M*P / d + 1)*B) := by
  let A := (F ×ˢ S).filter fun p => p.1 * p.2 = n
  let L := GapProduct.pairs M P n.val d
  let R := GapProduct.pairs M P (-n).val d
  have hcard : (∑ t ∈ F, (fibre S t n).card) = A.card := by
    calc
      _ = ∑ t ∈ F, ∑ s ∈ S, if t*s = n then 1 else 0 := by
        simp only [← sum_filter, sum_const, smul_eq_mul, mul_one, fibre]
      _ = _ := by
        rw [← sum_product', ← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [hcard]
  calc
    _ ≤ ((univ : Finset (Bool × Bool)) ×ˢ (L ∪ R)).card := by
      apply card_le_card_of_injOn code _ code_injective.injOn
      intro p hp
      obtain ⟨hh, he⟩ := mem_filter.mp hp
      obtain ⟨ht,hs'⟩ := mem_product.mp hh
      have hne : p.2 ≠ 0 := by
        intro hz
        exact hn (he.symm.trans (by simp [hz]))
      have hbox : (distance p.1, p.2.natAbs) ∈ Icc 1 M ×ˢ Icc 1 P :=
        mem_product.mpr ⟨mem_Icc.mpr (hf _ ht),
          mem_Icc.mpr ⟨Int.natAbs_pos.mpr hne,hs _ hs'⟩⟩
      refine mem_product.mpr ⟨mem_univ _, mem_union.mpr ?_⟩
      rcases abs_prod he with h|h
      · exact Or.inl (mem_filter.mpr ⟨hbox,h⟩)
      · exact Or.inr (mem_filter.mpr ⟨hbox,h⟩)
    _ ≤ _ := by
      rw [card_product, card_univ, Fintype.card_prod, Fintype.card_bool]
      have hu := (card_union_le L R).trans
        (Nat.add_le_add (GapProduct.card_pairs_le n.val d hb)
          (GapProduct.card_pairs_le (-n).val d hb))
      omega

/-- On one dyadic range the main term of the product count cancels the
decay of the geometric sum. Its end error is charged at the trivial bound Q. -/
theorem fibre_shell (S : Finset ℤ) {P : ℕ} (hs : ∀ s ∈ S, s.natAbs ≤ P)
    (Q : ℕ) (n : ZMod d) (hn : n ≠ 0) (F : Finset (ZMod d))
    {L : ℕ} (hL : 0 < L) (hf : ∀ t ∈ F, L ≤ distance t ∧ distance t ≤ 2*L)
    {B : ℕ} (hb : ∀ m ∈ Icc 1 (2*L*P), m.divisors.card ≤ B) :
    (∑ t ∈ F, ((fibre S t n).card : ℝ) * ‖interval Q t‖) ≤
      8 * B * ((P : ℝ) + Q) := by
  let A := min (Q : ℝ) (d / (2*(L:ℝ)))
  have hL' : 0 < 2 * (L : ℝ) := by positivity
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos _)
  have hA : 0 ≤ A := le_min (Nat.cast_nonneg _) (div_nonneg hd.le hL'.le)
  have hdec : 2 * (L:ℝ) * A ≤ d := (le_div_iff₀' hL').mp (min_le_right _ _)
  have hu := fibre_count S hs n hn F (M := 2*L)
    (fun t ht => ⟨hL.trans_le (hf t ht).1, (hf t ht).2⟩) hb
  have hcast : ((2*L*P / d : ℕ) : ℝ) * d ≤ 2 * (L:ℝ) * P := by
    exact_mod_cast Nat.div_mul_le_self (2*L*P) d
  have hx : ((2*L*P / d : ℕ) : ℝ) * A ≤ P := by
    apply (mul_le_mul_iff_right₀ hd).mp
    calc
      _ = ((2*L*P / d : ℕ) : ℝ) * d * A := by ring
      _ ≤ 2 * (L:ℝ) * P * A := mul_le_mul_of_nonneg_right hcast hA
      _ = 2 * (L:ℝ) * A * P := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hdec (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ t ∈ F, ((fibre S t n).card : ℝ) * A := by
      refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
        (le_min (interval_le Q t) ((le_div_iff₀' hL').mpr ?_)) (Nat.cast_nonneg _)
      refine le_trans ?_ (interval_decay Q t)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hf t ht).1) (by norm_num)) (norm_nonneg _)
    _ ≤ (↑(8 * ((2*L*P / d + 1)*B) : ℕ) : ℝ) * A := by
      rw [← sum_mul, ← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hA
    _ = 8 * B * (((2*L*P / d : ℕ) : ℝ) * A + A) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hx (min_le_left _ _)) (by positivity)

/-- A uniform logarithmic loss for all nonzero differences of labels. -/
theorem weighted_product (S : Finset ℤ) {P : ℕ} (hs : ∀ s ∈ S, s.natAbs ≤ P)
    (Q : ℕ) (n : ZMod d) (hn : n ≠ 0)
    {B : ℕ} (hb : ∀ m ∈ Icc 1 (2*d*P), m.divisors.card ≤ B) :
    (∑ t ∈ univ.erase (0 : ZMod d), ((fibre S t n).card : ℝ) * ‖interval Q t‖) ≤
      ((Nat.log 2 d : ℝ) + 1) * (8 * B * ((P : ℝ) + Q)) := by
  let J := univ.erase (0 : ZMod d)
  let f (t : ZMod d) := Nat.log 2 (distance t)
  have he : ∀ t ∈ J, f t ∈ range (Nat.log 2 d + 1) := by
    intro t _
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.log_mono_right (by have := twice_distance t; omega : distance t ≤ d)))
  rw [← sum_fiberwise_of_maps_to he]
  calc
    _ ≤ ∑ _j ∈ range (Nat.log 2 d + 1), 8 * B * ((P : ℝ) + Q) := by
      refine sum_le_sum fun j hj => ?_
      have hj' : j ≤ Nat.log 2 d := Nat.le_of_lt_succ (mem_range.mp hj)
      have hL : 2^j ≤ d := (Nat.pow_le_pow_right (by norm_num : (0:ℕ)<2) hj').trans
        (Nat.pow_log_le_self 2 (NeZero.ne d))
      apply fibre_shell S hs Q n hn _ (L := 2^j) (by positivity)
      · intro t ht
        obtain ⟨hmem, h⟩ := mem_filter.mp ht
        have hp := distance_pos (mem_erase.mp hmem).1
        change Nat.log 2 (distance t) = j at h
        rw [← h]
        refine ⟨Nat.pow_log_le_self 2 hp.ne', ?_⟩
        have hu := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (distance t)
        rw [pow_succ'] at hu
        exact hu.le
      · intro m hm
        exact hb _ (mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans
          (Nat.mul_le_mul_right P (Nat.mul_le_mul_left 2 hL))⟩)
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]

/-- Explicit divisor loss in the completed interval estimate. -/
def loss (d P : ℕ) : ℝ :=
  ((Nat.log 2 d : ℝ) + 1) * (8 * ((Icc 1 (2*d*P)).sup (fun m => m.divisors.card) : ℕ))

/-- Finite core of (TA4) for one reduced denominator: only witnesses and
the size of the signed errors are hypotheses. All weighted label collisions
are retained, including those between distinct dual vectors. -/
theorem source_explicit {ι : Type*} (S : Finset ℤ) {P : ℕ} (hs : ∀ s ∈ S, s.natAbs ≤ P)
    (Q : ℕ) (J : Finset ι) (f : ι → ZMod d) (b : ι → ℂ) (W : Finset (ZMod d))
    (hw : ∀ w ∈ W, ∃ s ∈ S, ∃ q ∈ Icc 1 Q, s*w = (q : ZMod d)) :
    (∑ w ∈ W, ‖CrossDual.packet J f b w‖^2) ≤
      (S.card : ℝ) * Q * collisions J f b +
        loss d P * ((P : ℝ) + Q) * (∑ a ∈ J, ‖b a‖)^2 := by
  refine source S Q J f b W hw (by unfold loss; positivity) ?_
  intro n hn
  simpa only [loss, mul_assoc] using weighted_product S hs Q n hn
    (fun m hm => le_sup (f := fun i : ℕ => i.divisors.card) hm)

end GrossCrossings.Directional.ThinArc
