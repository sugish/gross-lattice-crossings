import GrossCrossings.Directional.SignFiberHorizontalCRT
import Mathlib.Data.ZMod.Units

/-!
# Doubled horizontal sums on free rows

Fix all vertical numerators, each killed by two modulo its order. Even
when one denominator is even, doubling the horizontal sum gives a uniform
unit of order Q / gcd(Q,2). The proof uses the transitive action of lifted
units, so neither parity nor the multiplicities of the lifts have to be
treated separately. This is the unit law of §2 of `poisson-fiber-inputs.md`.
-/

namespace GrossCrossings.Directional.SignFiberDoubleRow

open Finset SignFiberGrid SignFiberHorizontalCRT SignQuadruples
open scoped Classical
noncomputable section

section Units

variable {Q D n : ℕ} [NeZero Q]

private theorem cast_val {d : ℕ} (hd : d ∣ Q) (u : (ZMod Q)ˣ) (x : ℕ) :
    (((u : ZMod Q) * x).val : ZMod d) =
      (ZMod.unitsMap hd u : ZMod d) * (x : ZMod d) := by
  have h := congrArg (ZMod.castHom hd (ZMod d)) (ZMod.natCast_zmod_val ((u : ZMod Q) * (x : ZMod Q)))
  rw [map_natCast, map_mul, map_natCast] at h
  exact h

private def act (h : D ∣ Q) (u : (ZMod Q)ˣ) (x : Allowed Q D) : Allowed Q D := by
  refine ⟨((u : ZMod Q) * x.val).val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ?_⟩⟩
  rw [Nat.coprime_comm, ← ZMod.isUnit_iff_coprime, cast_val h]
  exact (ZMod.unitsMap h u).isUnit.mul
    ((ZMod.isUnit_iff_coprime _ _).mpr (mem_filter.mp x.property).2.symm)

private theorem act_undo (h : D ∣ Q) (u : (ZMod Q)ˣ) (x : Allowed Q D) :
    act h u⁻¹ (act h u x) = x := by
  apply Subtype.ext
  change ((↑u⁻¹ : ZMod Q) * (↑((↑u : ZMod Q) * x.val).val : ZMod Q)).val = x.val
  rw [ZMod.natCast_zmod_val, ← mul_assoc, Units.inv_mul, one_mul]
  exact ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp x.property).1)

private def perm (h : D ∣ Q) (u : (ZMod Q)ˣ) : Equiv.Perm (Allowed Q D) where
  toFun := act h u
  invFun := act h u⁻¹
  left_inv := act_undo h u
  right_inv x := by simpa using act_undo h u⁻¹ x

variable [NeZero n]

/-- Any unit multiplier modulo a divisor of D gives the same law.
The input is uniform on residues modulo Q coprime to D. -/
theorem unit_mean (h : D ∣ Q) (hd : n ∣ D) (u : (ZMod n)ˣ)
    (f : ZMod n → ℝ) :
    (∑ x : Allowed Q D, f ((u : ZMod n) * x.val)) / Fintype.card (Allowed Q D) =
      (∑ v : (ZMod n)ˣ, f v) / Fintype.card (ZMod n)ˣ := by
  have hn := hd.trans h
  let F := fun x : Allowed Q D => (u : ZMod n) * x.val
  have inv (v : (ZMod n)ˣ) : (∑ x, f ((v : ZMod n) * F x)) = ∑ x, f (F x) := by
    obtain ⟨w,rfl⟩ := ZMod.unitsMap_surjective hn v
    refine (sum_congr rfl ?_).trans (Equiv.sum_comp (perm h w) (fun x => f (F x)))
    intro x _
    change f (_ * ((u : ZMod n) * _)) = f ((u : ZMod n) *
      (↑((w : ZMod Q) * x.val).val : ZMod n))
    rw [cast_val hn, mul_left_comm]
  have full (x : Allowed Q D) : (∑ v : (ZMod n)ˣ, f ((v : ZMod n) * F x)) = ∑ v : (ZMod n)ˣ, f v := by
    have hx : IsUnit (F x) := u.isUnit.mul ((ZMod.isUnit_iff_coprime _ _).mpr
      (Nat.Coprime.of_dvd (dvd_refl _) hd (mem_filter.mp x.property).2.symm))
    exact Equiv.sum_comp (Equiv.mulRight hx.unit) (fun v : (ZMod n)ˣ => f v)
  have he : (∑ v : (ZMod n)ˣ, ∑ x, f ((v : ZMod n) * F x)) =
      ∑ x : Allowed Q D, ∑ v : (ZMod n)ˣ, f ((v : ZMod n) * F x) := sum_comm
  simp_rw [inv, full, sum_const, card_univ, nsmul_eq_mul] at he
  have ha : Nonempty (Allowed Q D) := by
    refine ⟨⟨(1 : ZMod Q).val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ?_⟩⟩⟩
    have hu := (ZMod.val_coe_unit_coprime (1 : (ZMod Q)ˣ)).symm
    exact Nat.Coprime.of_dvd h (dvd_refl _) hu
  have hj := Fintype.card_pos (α := Allowed Q D)
  have hk := Fintype.card_pos (α := (ZMod n)ˣ)
  rw [div_eq_div_iff (by positivity) (by positivity), mul_comm, mul_comm _ (Fintype.card (Allowed Q D) : ℝ)]
  exact he

end Units

/-- The effective order after doubling. -/
def reduced (Q : ℕ) : ℕ := Q / Nat.gcd Q 2

theorem reduced_pos {Q : ℕ} (hQ : 0 < Q) : 0 < reduced Q :=
  Nat.div_pos (Nat.le_of_dvd hQ (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left 2 hQ)

private theorem reduced_dvd {Q D : ℕ} (hQ : 0 < Q) (h : Q ∣ 2 * D) :
    reduced Q ∣ D := by
  have hg := Nat.gcd_pos_of_pos_left 2 hQ
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply (Nat.mul_dvd_mul_iff_left hg).mp
  rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact h

private theorem unit_average {Q D n : ℕ} [NeZero Q] [NeZero n]
    (h : D ∣ Q) (hd : n ∣ D) (u : (ZMod n)ˣ) (f : ZMod n → ℝ) :
    (∑ x ∈ (range Q).filter D.Coprime, f ((u : ZMod n) * x)) /
      ((range Q).filter D.Coprime).card =
      (∑ v : (ZMod n)ˣ, f v) / Fintype.card (ZMod n)ˣ := by
  refine Eq.trans ?_ (unit_mean h hd u f)
  rw [Fintype.card_coe]
  congr 1
  exact (Finset.sum_attach ((range Q).filter D.Coprime) (fun x => f ((u : ZMod n) * x))).symm

/-- Conditional mean of a doubled horizontal coordinate after reducing
its denominator. This also works with any D dividing Q such that Q divides 2D. -/
theorem doubled_mean {Q D : ℕ} (hQ : 0 < Q) (h : D ∣ Q) (hf : Q ∣ 2 * D)
    (f : AddCircle (1 : ℝ) → ℝ) :
    (∑ x ∈ (range Q).filter D.Coprime, f ((2 : ℕ) •
        (↑((x : ℝ) / Q) : AddCircle (1 : ℝ)))) / ((range Q).filter D.Coprime).card =
    (∑ a ∈ (range (reduced Q)).filter (reduced Q).Coprime,
      f (↑((a : ℝ) / reduced Q))) / ((range (reduced Q)).filter (reduced Q).Coprime).card := by
  let : NeZero Q := ⟨hQ.ne'⟩
  let : NeZero (reduced Q) := ⟨(reduced_pos hQ).ne'⟩
  have hg := Nat.gcd_pos_of_pos_left 2 hQ
  let r := 2 / Nat.gcd Q 2
  let u : (ZMod (reduced Q))ˣ := ZMod.unitOfCoprime r (Nat.coprime_div_gcd_div_gcd hg).symm
  let F := fun z : ZMod (reduced Q) => f (ZMod.toAddCircle z)
  have he := (unit_average h (reduced_dvd hQ hf) u F).trans
    (unit_average (dvd_refl (reduced Q)) (dvd_refl _) 1 F).symm
  have hs (x : ℕ) : F ((u : ZMod (reduced Q)) * x) =
      f ((2 : ℕ) • (↑((x : ℝ) / Q) : AddCircle (1 : ℝ))) := by
    change f (ZMod.toAddCircle ((r : ZMod (reduced Q)) * (x : ZMod (reduced Q)))) = _
    rw [← Nat.cast_mul, ZMod.toAddCircle_natCast, ← AddCircle.coe_nsmul, nsmul_eq_mul,
      ← mul_div_assoc, Nat.cast_mul]
    have hc : r * Q = 2 * reduced Q := by
      calc
        _ = r * (Nat.gcd Q 2 * reduced Q) := by rw [reduced, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
        _ = _ := by rw [← mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
    have hc' : (r : ℝ) * Q = ((2 : ℕ) : ℝ) * reduced Q := by exact_mod_cast hc
    congr 2
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (reduced_pos hQ).ne') (Nat.cast_ne_zero.mpr hQ.ne')]
    linear_combination (x : ℝ) * hc'
  simp_rw [hs] at he
  simpa [F, ZMod.toAddCircle_natCast] using he

variable {ι : Type*} [Fintype ι] (N : ι → ℕ)
  (hN : ∀ i, 0 < N i) (hc : Pairwise (fun i j => (N i).Coprime (N j)))
  (σ : ι → Bool)

include hc in
theorem free_dvd (y : ∀ i, Point (N i)) (hy : ∀ i, N i ∣ 2 * (y i).val.2) :
    (∏ i, N i) ∣ 2 * divisor N y := by
  have hp (i) : N i ∣ 2 * divisor N y := by
    have hg : N i ∣ 2 * Nat.gcd (y i).val.2 (N i) := by
      rw [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd (hy i) (dvd_mul_left _ _)
    exact hg.trans (Nat.mul_dvd_mul_left 2
      (dvd_prod_of_mem (fun j => Nat.gcd (y j).val.2 (N j)) (mem_univ i)))
  have h : (∏ i, (N i : ℤ)) ∣ ((2 * divisor N y : ℕ) : ℤ) :=
    prod_dvd_of_coprime (fun _ _ _ _ hij => (hc hij).isCoprime)
      (fun i _ => Nat.cast_dvd_cast (hp i))
  exact_mod_cast h

include hN hc in
/-- For a fixed vector of free rows the doubled signed horizontal sum
is uniform on the units of reduced product order. -/
theorem signed_doubled_mean (y : ∀ i, Point (N i)) (hy : ∀ i, N i ∣ 2 * (y i).val.2)
    (f : AddCircle (1 : ℝ) → ℝ) :
    (∑ x : GivenRows N y, f ((2 : ℕ) • (∑ i, sign (σ i) •
        (↑(((x.val i).val.1 : ℝ) / N i) : AddCircle (1 : ℝ))))) /
      Fintype.card (GivenRows N y) =
    (∑ a ∈ (range (reduced (∏ i, N i))).filter (reduced (∏ i, N i)).Coprime,
      f (↑((a : ℝ) / reduced (∏ i, N i)))) /
      ((range (reduced (∏ i, N i))).filter (reduced (∏ i, N i)).Coprime).card :=
  (horizontal_mean N hN hc σ y (fun z => f ((2 : ℕ) • z))).trans
    (doubled_mean (prod_pos fun i _ => hN i) (divisor_dvd N y) (free_dvd N hc y hy) f)

private theorem gcd_two_mul {a b : ℕ} (h : a.Coprime b) :
    Nat.gcd (a * b) 2 = Nat.gcd a 2 * Nat.gcd b 2 := by
  by_cases ha : 2 ∣ a
  · have hb : b.Coprime 2 := Nat.Coprime.of_dvd (dvd_refl _) ha h.symm
    rw [Nat.gcd_eq_right (dvd_mul_of_dvd_left ha b), Nat.gcd_eq_right ha, hb.gcd_eq_one, mul_one]
  have ha' := (Nat.prime_two.coprime_iff_not_dvd.mpr ha).symm
  by_cases hb : 2 ∣ b
  · rw [Nat.gcd_eq_right (dvd_mul_of_dvd_right hb a), Nat.gcd_eq_right hb, ha'.gcd_eq_one, one_mul]
  have hb' := (Nat.prime_two.coprime_iff_not_dvd.mpr hb).symm
  rw [(ha'.mul_left hb').gcd_eq_one, ha'.gcd_eq_one, hb'.gcd_eq_one, one_mul]

private theorem reduced_mul {a b : ℕ} (h : a.Coprime b) :
    reduced (a * b) = reduced a * reduced b := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right (a * b) (by decide : 0 < 2))
  unfold reduced
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), gcd_two_mul h,
    mul_mul_mul_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

include hc in
/-- The effective order equals the product of the local effective orders. -/
theorem reduced_prod : reduced (∏ i, N i) = ∏ i, reduced (N i) := by
  suffices ∀ s : Finset ι, reduced (∏ i ∈ s, N i) = ∏ i ∈ s, reduced (N i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [reduced]
  | @insert i s hi ih =>
    have h : (N i).Coprime (∏ j ∈ s, N j) :=
      Nat.coprime_prod_right_iff.mpr fun _ hj => hc (fun he => hi (he.symm ▸ hj))
    rw [prod_insert hi, prod_insert hi, reduced_mul h, ih]

end

end GrossCrossings.Directional.SignFiberDoubleRow
