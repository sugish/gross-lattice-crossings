import GrossCrossings.Directional.SignFiberGrid
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Signed sums of primitive residue pairs

The unrestricted sum in §2 of `poisson-fiber-inputs.md`. For each fixed
choice of signs the sum is a bijection from the independent primitive
grids onto the primitive grid of product order. Both coordinates use
the same unit at each index. The empty family is allowed.
-/

namespace GrossCrossings.Directional.SignFiberSignedCRT

open Finset SignFiberGrid SignFiberJordan SignQuadruples
open scoped Classical
noncomputable section

/-- The existing gcd condition agrees with Bézout primitivity in the residue ring. -/
theorem primitive_iff (a b n : ℕ) :
    IsCoprime (a : ZMod n) (b : ZMod n) ↔ (Nat.gcd a b).Coprime n := by
  rw [← ZMod.isUnit_iff_coprime]
  constructor
  · intro h
    exact h.isUnit_of_dvd' (Nat.cast_dvd_cast (Nat.gcd_dvd_left a b))
      (Nat.cast_dvd_cast (Nat.gcd_dvd_right a b))
  · rintro ⟨u, hu⟩
    have h : ((Nat.gcd a b : ℕ) : ZMod n) =
        (a : ZMod n) * (Nat.gcdA a b : ZMod n) +
        (b : ZMod n) * (Nat.gcdB a b : ZMod n) := by
      simpa using congrArg (fun k : ℤ => (k : ZMod n)) (Nat.gcd_eq_gcd_ab a b)
    refine ⟨(↑u⁻¹ : ZMod n) * (Nat.gcdA a b : ZMod n),
            (↑u⁻¹ : ZMod n) * (Nat.gcdB a b : ZMod n), ?_⟩
    calc
      _ = (↑u⁻¹ : ZMod n) * (↑u : ZMod n) := by rw [hu, h]; ring
      _ = 1 := u.inv_val

private abbrev Residues (n : ℕ) := {x : ZMod n × ZMod n // IsCoprime x.1 x.2}

private def residues (n : ℕ) (hn : 0 < n) : Point n ≃ Residues n := by
  letI : NeZero n := ⟨hn.ne'⟩
  refine
    { toFun := fun x => ⟨(x.val.1, x.val.2), ?_⟩
      invFun := fun x => ⟨(x.val.1.val, x.val.2.val), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [primitive_iff, Nat.Coprime, Nat.gcd_assoc]
    exact (mem_filter.mp x.property).2
  · refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr x.val.1.val_lt,
        mem_range.mpr x.val.2.val_lt⟩, ?_⟩
    rw [← Nat.gcd_assoc, ← Nat.coprime_iff_gcd_eq_one, ← primitive_iff,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact x.property
  · intro x
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp x.property).1
    exact Subtype.ext (Prod.ext (ZMod.val_natCast_of_lt (mem_range.mp ha))
      (ZMod.val_natCast_of_lt (mem_range.mp hb)))
  · intro x
    exact Subtype.ext (Prod.ext (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _))

variable {ι : Type*} [Fintype ι] (N : ι → ℕ)

private def other (i : ι) : ℕ := ∏ j ∈ univ.erase i, N j

private theorem other_mul (i : ι) : other N i * N i = ∏ j, N j :=
  prod_erase_mul _ _ (mem_univ i)

variable (hN : ∀ i, 0 < N i) (hc : Pairwise (fun i j => (N i).Coprime (N j)))
  (σ : ι → Bool)

/-- The signed complementary product, viewed as a unit at index `i`. -/
def factor (i : ι) : (ZMod (N i))ˣ :=
  let u := ZMod.unitOfCoprime (other N i) (n := N i)
    (Nat.coprime_prod_left_iff.mpr fun _ hj => hc (mem_erase.mp hj).1)
  if σ i then u else -u

private theorem scale_coprime {n : ℕ} (u : (ZMod n)ˣ) {x y : ZMod n}
    (h : IsCoprime x y) : IsCoprime ((u : ZMod n) * x) ((u : ZMod n) * y) := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨↑u⁻¹ * a, ↑u⁻¹ * b, ?_⟩
  calc
    _ = (↑u⁻¹ : ZMod n) * ↑u * (a * x + b * y) := by ring
    _ = 1 := by simp [hab]

private def scale {n : ℕ} (u : (ZMod n)ˣ) : Equiv.Perm (Residues n) where
  toFun x := ⟨(↑u * x.val.1, ↑u * x.val.2), scale_coprime u x.property⟩
  invFun x := ⟨(↑u⁻¹ * x.val.1, ↑u⁻¹ * x.val.2), scale_coprime u⁻¹ x.property⟩
  left_inv x := by apply Subtype.ext; simp [← mul_assoc]
  right_inv x := by apply Subtype.ext; simp [← mul_assoc]

private theorem crt_iff (a b : ZMod (∏ i, N i)) :
    IsCoprime a b ↔ ∀ i, IsCoprime (ZMod.prodEquivPi N hc a i) (ZMod.prodEquivPi N hc b i) := by
  let e := ZMod.prodEquivPi N hc
  constructor
  · rintro ⟨x,y,h⟩ i
    refine ⟨e x i,e y i,?_⟩
    simpa only [map_add, map_mul, map_one, Pi.add_apply, Pi.mul_apply, Pi.one_apply]
      using congrFun (congrArg e h) i
  · intro h
    unfold IsCoprime at h
    choose x y hxy using h
    refine ⟨e.symm x, e.symm y, e.injective ?_⟩
    rw [map_add, map_mul, map_mul, map_one, e.apply_symm_apply, e.apply_symm_apply]
    exact funext hxy

private def splitCRT : Residues (∏ i, N i) ≃ (∀ i, Residues (N i)) := by
  let e := ZMod.prodEquivPi N hc
  refine
    { toFun := fun x i => ⟨(e x.val.1 i, e x.val.2 i),
        (crt_iff N hc _ _).mp x.property i⟩
      invFun := fun x => ⟨(e.symm (fun i => (x i).val.1), e.symm (fun i => (x i).val.2)), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · apply (crt_iff N hc _ _).mpr
    change ∀ i, IsCoprime (e (e.symm _) i) (e (e.symm _) i)
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact fun i => (x i).property
  · intro x
    apply Subtype.ext
    exact Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _)
  · intro x
    funext i
    apply Subtype.ext
    exact Prod.ext (congrFun (e.apply_symm_apply _) i) (congrFun (e.apply_symm_apply _) i)

/-- For every fixed sign pattern the signed sum is uniform on the full
primitive grid of product order. Its coordinate formulas appear below. -/
def signedEquiv : (∀ i, Point (N i)) ≃ Point (∏ i, N i) :=
  (Equiv.piCongrRight (fun i => (residues _ (hN i)).trans (scale (factor N hc σ i)))).trans
    ((splitCRT N hc).symm.trans (residues _ (prod_pos fun i _ => hN i)).symm)

private theorem crt_sum (a : ι → ℕ) (i : ι) :
    ZMod.prodEquivPi N hc (∑ j, sign (σ j) •
        ((other N j * a j : ℕ) : ZMod (∏ k, N k))) i =
      (factor N hc σ i : ZMod (N i)) * a i := by
  rw [ZMod.prodEquivPi_apply, map_sum, sum_eq_single i]
  · rw [map_zsmul, map_natCast, Nat.cast_mul]
    cases h : σ i <;> simp [h, sign, factor] <;> rfl
  · intro j _ hji
    have hd : N i ∣ other N j := dvd_prod_of_mem N (mem_erase.mpr ⟨Ne.symm hji, mem_univ _⟩)
    rw [map_zsmul, map_natCast, Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hd,
      zero_mul, smul_zero]
  · simp

private def coord (b : Bool) (x : ℕ × ℕ) : ℕ := if b then x.2 else x.1

private theorem signed_numerator (x : ∀ i, Point (N i)) (b : Bool) :
    (coord b (signedEquiv N hN hc σ x).val : ZMod (∏ i, N i)) =
      ∑ j, sign (σ j) •
        ((other N j * coord b (x j).val : ℕ) : ZMod (∏ i, N i)) := by
  let y := fun i => scale (factor N hc σ i) (residues _ (hN i) (x i))
  have hD : 0 < ∏ i, N i := prod_pos fun i _ => hN i
  have hp : splitCRT N hc (residues _ hD (signedEquiv N hN hc σ x)) = y := by
    change splitCRT N hc (residues _ hD ((residues _ hD).symm ((splitCRT N hc).symm y))) = y
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply (ZMod.prodEquivPi N hc).injective
  funext i
  rw [crt_sum]
  have h := congrArg Subtype.val (congrFun hp i)
  cases b
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private theorem circle_coord (x : ∀ i, Point (N i)) (b : Bool) :
    (↑((coord b (signedEquiv N hN hc σ x).val : ℝ) / (∏ i, N i : ℕ)) : AddCircle (1 : ℝ)) =
      ∑ i, sign (σ i) • (↑((coord b (x i).val : ℝ) / N i) : AddCircle (1 : ℝ)) := by
  have hD : 0 < ∏ i, N i := prod_pos fun i _ => hN i
  let : NeZero (∏ i, N i) := ⟨hD.ne'⟩
  rw [← ZMod.toAddCircle_natCast, signed_numerator, map_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [map_zsmul, ZMod.toAddCircle_natCast, Nat.cast_mul]
  have hother : 0 < other N i := prod_pos fun j _ => hN j
  have hh : (other N i : ℝ) ≠ 0 := by positivity
  rw [← other_mul N i, Nat.cast_mul, mul_div_mul_left _ _ hh]

/-- The vertical coordinate is the signed sum modulo one. A common
shift may thus be added after applying the equivalence. -/
theorem ordinate_signedEquiv (x : ∀ i, Point (N i)) :
    ordinate (signedEquiv N hN hc σ x) =
      SignFiberCRT.vertical 0 (fun i => ordinate (x i)) σ := by
  rw [SignFiberCRT.vertical, zero_add]
  exact circle_coord N hN hc σ x true

/-- The same bijection realizes the signed sum on the horizontal axis. -/
theorem abscissa_signedEquiv (x : ∀ i, Point (N i)) :
    (↑(((signedEquiv N hN hc σ x).val.1 : ℝ) / (∏ i, N i : ℕ)) : AddCircle (1 : ℝ)) =
      ∑ i, sign (σ i) • (↑(((x i).val.1 : ℝ) / N i) : AddCircle (1 : ℝ)) :=
  circle_coord N hN hc σ x false

/-- Equality of finite means for all tests of the resulting pair. This is
the pushforward of the uniform product law, including tests of both axes. -/
theorem signed_mean (f : Point (∏ i, N i) → ℝ) :
    (∑ x, f (signedEquiv N hN hc σ x)) / Fintype.card (∀ i, Point (N i)) =
    (∑ z, f z) / Fintype.card (Point (∏ i, N i)) := by
  rw [Equiv.sum_comp, Fintype.card_congr (signedEquiv N hN hc σ)]

/-- No coordinate information about the row is lost modulo a local order. -/
theorem row_mod (x : ∀ i, Point (N i)) (i : ι) :
    ((signedEquiv N hN hc σ x).val.2 : ZMod (N i)) =
      (factor N hc σ i : ZMod (N i)) * (x i).val.2 := by
  have h := congrArg (fun z => ZMod.prodEquivPi N hc z i)
    (signed_numerator N hN hc σ x true)
  rw [crt_sum, ZMod.prodEquivPi_apply, map_natCast] at h
  exact h

end

end GrossCrossings.Directional.SignFiberSignedCRT
