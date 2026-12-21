import GrossCrossings.Directional.SignTorsion
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Fibers of a signed sum modulo simultaneous reversal

The vertical components may have smaller orders than the original points.
It suffices to know pairwise coprime annihilators. A sign is invisible
exactly when twice its vertical component vanishes. We count full rows
and rows normalized at any chosen coordinate, even an invisible one.
-/

namespace GrossCrossings.Directional.SignFiberCRT

open SignQuadruples

variable {ι G : Type*} [Fintype ι] [AddCommGroup G]

/-- The projected sum before identifying a point with its negative. -/
def vertical (t : G) (b : ι → G) (σ : ι → Bool) : G :=
  t + ∑ i, sign (σ i) • b i

/-- Reversing all input signs. -/
def flip (σ : ι → Bool) : ι → Bool := fun i => !(σ i)

omit [Fintype ι] in
@[simp] theorem flip_flip (σ : ι → Bool) : flip (flip σ) = σ := by
  funext i
  simp [flip]

theorem vertical_flip (t : G) (ht : (2 : ℕ) • t = 0) (b : ι → G) (σ : ι → Bool) :
    vertical t b (flip σ) = -vertical t b σ := by
  have ht' : -t = t := neg_eq_iff_add_eq_zero.mpr (by rwa [← two_nsmul])
  rw [vertical, vertical, neg_add, ht', ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  cases h : σ i <;> simp [flip, h, sign]

private theorem local_iff (x : G) (a c : Bool) :
    (addOrderOf x : ℤ) ∣ sign a - sign c ↔ ((2 : ℕ) • x ≠ 0 → a = c) := by
  rw [addOrderOf_dvd_iff_zsmul_eq_zero, sub_smul, sub_eq_zero]
  cases a <;> cases c <;>
    simp [sign, two_nsmul, neg_eq_iff_add_eq_zero, eq_neg_iff_add_eq_zero]

/-- Exact equality only constrains visible indices. No hypothesis on the shift is needed. -/
theorem vertical_eq_iff (t : G) (b : ι → G) (N : ι → ℕ)
    (hc : Pairwise (fun i j => (N i).Coprime (N j)))
    (hb : ∀ i, N i • b i = 0) (σ τ : ι → Bool) :
    vertical t b σ = vertical t b τ ↔ ∀ i, (2 : ℕ) • b i ≠ 0 → σ i = τ i := by
  have hd (i) := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hb i)
  have hp : Pairwise (fun i j => (addOrderOf (b i)).Coprime (addOrderOf (b j))) :=
    fun i j hij => Nat.Coprime.of_dvd (hd i) (hd j) (hc hij)
  have he := SignTorsion.zero_iff_dvd b hp (fun i => sign (σ i) - sign (τ i))
  simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero, local_iff] at he
  simpa only [vertical, add_right_inj] using he

/-- Equality up to sign on the target. The choice of reversal is shared
by all visible indices, including when there is only one such index. -/
def SameFiber (t : G) (b : ι → G) (σ τ : ι → Bool) : Prop :=
  vertical t b σ = vertical t b τ ∨ vertical t b σ = -vertical t b τ

theorem sameFiber_iff (t : G) (ht : (2 : ℕ) • t = 0) (b : ι → G) (N : ι → ℕ)
    (hc : Pairwise (fun i j => (N i).Coprime (N j)))
    (hb : ∀ i, N i • b i = 0) (σ τ : ι → Bool) :
    SameFiber t b σ τ ↔ (∀ i, (2 : ℕ) • b i ≠ 0 → σ i = τ i) ∨
      (∀ i, (2 : ℕ) • b i ≠ 0 → σ i = !(τ i)) := by
  rw [SameFiber, ← vertical_flip t ht, vertical_eq_iff t b N hc hb,
    vertical_eq_iff t b N hc hb]
  rfl

/-- Each free coordinate contributes exactly one binary choice. -/
private noncomputable def freeEquiv (P : ι → Prop) (τ : ι → Bool) :
    {σ : ι → Bool // ∀ i, ¬P i → σ i = τ i} ≃ ({i // P i} → Bool) := by
  classical
  refine
    { toFun := fun σ i => σ.val i.val
      invFun := fun v => ⟨fun i => if h : P i then v ⟨i,h⟩ else τ i, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro i hi
    exact dif_neg hi
  · intro σ
    apply Subtype.ext
    funext i
    by_cases h : P i
    · exact dif_pos h
    · exact (dif_neg h).trans (σ.property i h).symm
  · intro v
    funext i
    exact dif_pos i.property

/-- Number of indices on which reversing the sign has no effect. -/
noncomputable def invisible (b : ι → G) : ℕ :=
  Nat.card {i // (2 : ℕ) • b i = 0}

theorem vertical_card (t : G) (b : ι → G) (N : ι → ℕ)
    (hc : Pairwise (fun i j => (N i).Coprime (N j)))
    (hb : ∀ i, N i • b i = 0) (τ : ι → Bool) :
    Nat.card {σ // vertical t b σ = vertical t b τ} = 2 ^ invisible b := by
  let e := (Equiv.subtypeEquivRight fun σ => vertical_eq_iff t b N hc hb σ τ).trans
    (freeEquiv (fun i => (2 : ℕ) • b i = 0) τ)
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  rfl

private theorem card_or (P Q : (ι → Bool) → Prop)
    (hd : ∀ σ, P σ → Q σ → False) :
    Nat.card {σ // P σ ∨ Q σ} = Nat.card {σ // P σ} + Nat.card {σ // Q σ} := by
  classical
  have dis : Disjoint {σ | P σ} {σ | Q σ} :=
    Set.disjoint_left.mpr fun {σ} hp hq => hd σ hp hq
  exact (Nat.card_congr (Equiv.Set.union dis)).trans Nat.card_sum

/-- The two orientations give disjoint exact fibers if at least one
component is visible. This counts rows before quotienting by reversal. -/
theorem sameFiber_card_of_visible (t : G) (ht : (2 : ℕ) • t = 0) (b : ι → G)
    (N : ι → ℕ) (hc : Pairwise (fun i j => (N i).Coprime (N j)))
    (hb : ∀ i, N i • b i = 0) (ha : ∃ i, (2 : ℕ) • b i ≠ 0) (τ : ι → Bool) :
    Nat.card {σ // SameFiber t b σ τ} = 2 * 2 ^ invisible b := by
  obtain ⟨i, hi⟩ := ha
  have dis (σ) (h : vertical t b σ = vertical t b τ)
      (h' : vertical t b σ = vertical t b (flip τ)) : False := by
    have e := (vertical_eq_iff t b N hc hb τ (flip τ)).mp (h.symm.trans h') i hi
    cases he : τ i <;> simp [flip, he] at e
  simp only [SameFiber, ← vertical_flip t ht b τ]
  rw [card_or _ _ dis, vertical_card t b N hc hb, vertical_card t b N hc hb, two_mul]

/-- Normalize at an arbitrary coordinate. Each antipodal pair has exactly one
positive representative at that coordinate. -/
theorem twice_normalized_card (t : G) (ht : (2 : ℕ) • t = 0)
    (b : ι → G) (τ : ι → Bool) (i : ι) :
    2 * Nat.card {σ // SameFiber t b σ τ ∧ σ i = true} =
      Nat.card {σ // SameFiber t b σ τ} := by
  let A (σ : ι → Bool) := SameFiber t b σ τ ∧ σ i = true
  let B (σ : ι → Bool) := SameFiber t b σ τ ∧ σ i = false
  have h (σ) : SameFiber t b σ τ ↔ A σ ∨ B σ := by
    cases he : σ i <;> simp [A, B, he]
  have hd (σ) (ha : A σ) (hb : B σ) : False := by
    exact (by decide : true ≠ false) (ha.2.symm.trans hb.2)
  let f : (ι → Bool) ≃ (ι → Bool) := ⟨flip, flip, flip_flip, flip_flip⟩
  have hs (σ) : B σ ↔ A (f σ) := by
    have hf : SameFiber t b (flip σ) τ ↔ SameFiber t b σ τ := by
      rw [SameFiber, SameFiber, vertical_flip t ht, neg_inj, neg_eq_iff_eq_neg, or_comm]
    change _ ↔ SameFiber t b (flip σ) τ ∧ flip σ i = true
    rw [hf]
    simp [B, flip]
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), card_or A B hd,
    Nat.card_congr (Equiv.subtypeEquiv f hs), two_mul]

/-- With at least one visible component, the normalized fiber has exactly
two choices per invisible index, irrespective of the normalization index. -/
theorem normalized_card_of_visible (t : G) (ht : (2 : ℕ) • t = 0) (b : ι → G)
    (N : ι → ℕ) (hc : Pairwise (fun i j => (N i).Coprime (N j)))
    (hb : ∀ i, N i • b i = 0) (ha : ∃ i, (2 : ℕ) • b i ≠ 0) (τ : ι → Bool) (i : ι) :
    Nat.card {σ // SameFiber t b σ τ ∧ σ i = true} = 2 ^ invisible b := by
  have h := (twice_normalized_card t ht b τ i).trans
    (sameFiber_card_of_visible t ht b N hc hb ha τ)
  omega

/-- If all components are invisible there is only one fiber. Here the
global reversal must be removed from the invisible choices themselves. -/
theorem normalized_card_of_invisible (t : G) (ht : (2 : ℕ) • t = 0)
    (b : ι → G) (ha : ∀ i, (2 : ℕ) • b i = 0) (τ : ι → Bool) (i : ι) :
    Nat.card {σ // SameFiber t b σ τ ∧ σ i = true} = 2 ^ (Fintype.card ι - 1) := by
  have hall (σ) : SameFiber t b σ τ := by
    left
    rw [vertical, vertical]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j _
    have hj : -b j = b j := neg_eq_iff_add_eq_zero.mpr (by rw [← two_nsmul, ha])
    cases σ j <;> cases τ j <;> simp [sign, hj]
  let e : {σ // SameFiber t b σ τ} ≃ (ι → Bool) :=
    ⟨Subtype.val, fun σ => ⟨σ, hall σ⟩, fun _ => rfl, fun _ => rfl⟩
  have h := twice_normalized_card t ht b τ i
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, Nat.card_eq_fintype_card (α := ι)] at h
  have hn := Fintype.card_pos_iff.mpr (Nonempty.intro i)
  have he : (2 : ℕ) ^ Fintype.card ι = 2 * 2 ^ (Fintype.card ι - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [he] at h
  omega

end GrossCrossings.Directional.SignFiberCRT
