import GrossCrossings.Directional.SignFiberVerticalSieve
import GrossCrossings.Directional.SignFiberHorizontal
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Two external rows in a dyadic tail estimate

Condition on all the local vertical coordinates being visible. Two different
signs pinned at a common index give two nonempty blocks, of agreement and
disagreement. The doubled block sums are nonzero by coprimality. Their two
arc counts have no additive endpoint term. We count inputs by an injection
which retains the horizontal coordinates, without assuming block independence.
-/

namespace GrossCrossings.Directional.SignFiberDyadicCRT

open Finset SignQuadruples SignFiberGrid SignFiberIndependence SignFiberVerticalSieve
  SignFiberAgreement SignFiberHorizontal
open scoped Classical
noncomputable section

local notation "C" => AddCircle (1 : ℝ)

private def short (D : ℕ) (v : ℝ) : Finset C :=
  let I := Icc 1 ⌊v * D⌋₊
  I.image (fun a : ℕ => (↑((a : ℝ) / D) : C)) ∪
    I.image (fun a : ℕ => -(↑((a : ℝ) / D) : C))

private theorem short_card (D : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    ((short D v).card : ℝ) ≤ 2 * (v * D) := by
  let I := Icc 1 ⌊v * D⌋₊
  have hc : (short D v).card ≤ I.card + I.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hf : (⌊v * (D : ℝ)⌋₊ : ℝ) ≤ v * D := Nat.floor_le (by positivity)
  have he : ((short D v).card : ℝ) ≤ (I.card : ℝ) + I.card := by exact_mod_cast hc
  simp only [I, Nat.card_Icc, Nat.add_sub_cancel, ← two_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left hf (by positivity))

private theorem mem_short {D : ℕ} {v : ℝ} {z : C} (hD : 0 < D) (hz : z ≠ 0)
    (hk : D • z = 0) (hb : ‖z‖ ≤ v) : z ∈ short D v := by
  obtain ⟨a,ha,he⟩ := (AddCircle.nsmul_eq_zero_iff hD).mp hk
  rw [mul_one] at he
  subst z
  have hp : 0 < a := Nat.pos_of_ne_zero (fun h => hz (by simp [h]))
  have h := AddCircle.norm_div_natCast (p := (1 : ℝ)) (m := a) (n := D)
  rw [mul_one, one_mul, Nat.mod_eq_of_lt ha] at h
  rw [h, div_le_iff₀ (by positivity : 0 < (D : ℝ))] at hb
  have hl := Nat.le_floor hb
  apply mem_union.mpr
  rcases le_total a (D - a) with h₁ | h₁
  · rw [min_eq_left h₁] at hl
    exact Or.inl (mem_image.mpr ⟨a, mem_Icc.mpr ⟨hp, hl⟩, rfl⟩)
  · rw [min_eq_right h₁] at hl
    refine Or.inr (mem_image.mpr ⟨D - a, mem_Icc.mpr ⟨by omega, hl⟩, ?_⟩)
    rw [Nat.cast_sub ha.le, sub_div, div_self (by positivity : (D : ℝ) ≠ 0),
      AddCircle.coe_sub, AddCircle.coe_period, zero_sub, neg_neg]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (N : ι → ℕ) (hc : Pairwise (fun i j => (N i).Coprime (N j)))

include hc in
private theorem separate (x : ι → C) (hx : ∀ i, N i • x i = 0)
    (J : Finset ι) (h : ∑ i ∈ J, x i = 0) : ∀ i ∈ J, x i = 0 := by
  have hd i := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hx i)
  have hp : Pairwise (fun i j => (addOrderOf (x i)).Coprime (addOrderOf (x j))) :=
    fun i j hij => Nat.Coprime.of_dvd (hd i) (hd j) (hc hij)
  let z := fun i => if i ∈ J then (1 : ℤ) else 0
  have he : ∑ i, z i • x i = 0 := by
    simpa only [z, ite_smul, one_smul, zero_smul, ← sum_filter, filter_mem_eq_inter,
      univ_inter] using h
  intro i hi
  have hi' := addOrderOf_dvd_iff_zsmul_eq_zero.mp
    ((SignTorsion.zero_iff_dvd x hp z).mp he i)
  simpa [z, hi] using hi'

private def doubled (σ : ι → Bool) (x : ∀ i, Point (N i)) (i : ι) : C :=
  (2 : ℕ) • sign (σ i) • ordinate (x i)

variable (hp : ∀ i, 0 < N i)

omit [Fintype ι] [DecidableEq ι] in
include hp in
private theorem doubled_killed (σ : ι → Bool) (x : ∀ i, Point (N i)) (i : ι) :
    N i • doubled N σ x i = 0 := by
  unfold doubled
  rw [smul_comm, smul_comm (N i : ℕ) (sign (σ i)),
    (multiple_zero (hp i) (x i) _).mpr (dvd_mul_right _ _), smul_zero, smul_zero]

include hp hc in
private theorem nonzero (σ : ι → Bool) (x : ∀ i, Point (N i))
    (hx : x ∈ avoiding (freeSigns (vertical N))) (J : Finset ι) (hJ : J.Nonempty) :
    ∑ i ∈ J, doubled N σ x i ≠ 0 := by
  intro he
  obtain ⟨i, hi⟩ := hJ
  have hz := separate N hc _ (doubled_killed N hp σ x) J he i hi
  apply ((avoiding_iff N hp x).mp hx i)
  apply (multiple_zero (hp i) (x i) 2).mp
  cases hσ : σ i <;> simpa [doubled, hσ, sign] using hz

omit [Fintype ι] [DecidableEq ι] in
include hp in
private theorem block_killed (σ : ι → Bool) (x : ∀ i, Point (N i)) (J : Finset ι) :
    (∏ i ∈ J, N i) • (∑ i ∈ J, doubled N σ x i) = 0 := by
  rw [smul_sum]
  exact sum_eq_zero fun i hi =>
    addOrderOf_dvd_iff_nsmul_eq_zero.mp
      ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr (doubled_killed N hp σ x i)).trans
        (dvd_prod_of_mem N hi))

private def horizontal (x : ∀ i, Point (N i)) : ∀ i, Fin (N i) :=
  fun i => ⟨(x i).val.1, mem_range.mp (mem_product.mp (mem_filter.mp (x i).property).1).1⟩

private def tag (σ : ι → Bool) (J : Finset ι) (x : ∀ i, Point (N i)) :
    (∀ i, Fin (N i)) × C × C :=
  (horizontal N x, ∑ i ∈ J, doubled N σ x i, ∑ i ∈ Jᶜ, doubled N σ x i)

private theorem same_row {n : ℕ} (hn : 0 < n) {x y : Point n}
    (h : ordinate x = ordinate y) : x.val.2 = y.val.2 := by
  have hr (z : Point n) : (z.val.2 : ℝ) / n ∈ Set.Ico 0 (0 + 1) := by
    have hz := mem_range.mp (mem_product.mp (mem_filter.mp z.property).1).2
    refine ⟨by positivity, ?_⟩
    rw [zero_add, div_lt_one (by positivity : (0 : ℝ) < n)]
    exact_mod_cast hz
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hr x) (hr y)).mp h
  have hne : (n : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hne hne] at he
  exact Nat.cast_injective (mul_right_cancel₀ hne he)

variable (ho : ∀ i, (N i).Coprime 2)

include hp hc ho in
private theorem tag_injective (σ : ι → Bool) (J : Finset ι) :
    Function.Injective (tag N σ J) := by
  intro x y he
  have ha : horizontal N x = horizontal N y := congrArg Prod.fst he
  have h₁ : (∑ i ∈ J, doubled N σ x i) = ∑ i ∈ J, doubled N σ y i :=
    congrArg (fun z => z.2.1) he
  have h₂ : (∑ i ∈ Jᶜ, doubled N σ x i) = ∑ i ∈ Jᶜ, doubled N σ y i :=
    congrArg (fun z => z.2.2) he
  let w := fun i => doubled N σ x i - doubled N σ y i
  have hw (i) : N i • w i = 0 := by
    unfold w
    rw [smul_sub, doubled_killed N hp, doubled_killed N hp, sub_zero]
  have hs : ∑ i, w i = 0 := by
    unfold w
    rw [sum_sub_distrib, ← sum_add_sum_compl J, ← sum_add_sum_compl J (doubled N σ y), h₁, h₂,
      sub_self]
  funext i
  have hz := separate N hc w hw univ hs i (mem_univ i)
  have htw : (2 : ℕ) • (ordinate (x i) - ordinate (y i)) = 0 := by
    rw [smul_sub, sub_eq_zero]
    have hxy := sub_eq_zero.mp hz
    cases hσ : σ i <;> simpa [doubled, sign, hσ] using hxy
  have hn : N i • (ordinate (x i) - ordinate (y i)) = 0 := by
    rw [smul_sub, (multiple_zero (hp i) (x i) _).mpr (dvd_mul_right _ _),
      (multiple_zero (hp i) (y i) _).mpr (dvd_mul_right _ _), sub_zero]
  have horder := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr htw)
  rw [(ho i).gcd_eq_one] at horder
  have h1 := addOrderOf_dvd_iff_nsmul_eq_zero.mp horder
  rw [one_smul] at h1
  have hb := sub_eq_zero.mp h1
  exact Subtype.ext (Prod.ext (congrArg Fin.val (congrFun ha i)) (same_row (hp i) hb))

/-- Both external rows pass the closed vertical test of radius v. -/
def both (σ τ : ι → Bool) (t : C) (v : ℝ) (x : ∀ i, Point (N i)) : Prop :=
  ‖SignFiberCRT.vertical t (fun i => ordinate (x i)) σ‖ ≤ v ∧
    ‖SignFiberCRT.vertical t (fun i => ordinate (x i)) τ‖ ≤ v

private theorem split_bound (σ τ : ι → Bool) (t : C) (ht : (2 : ℕ) • t = 0)
    {v : ℝ} (x : ∀ i, Point (N i)) (h : both N σ τ t v x) :
    ‖∑ i ∈ agreement σ τ, doubled N σ x i‖ ≤ 2*v ∧
      ‖∑ i ∈ (agreement σ τ)ᶜ, doubled N σ x i‖ ≤ 2*v := by
  let b := fun i => ordinate (x i)
  let U := block b σ (agreement σ τ)
  let V := block b σ (agreement σ τ)ᶜ
  have hs := split_rows b σ τ
  have h₁ : ‖t + (U + V)‖ ≤ v := by
    change ‖t + (block b σ _ + block b σ _)‖ ≤ v
    rw [← hs.1]
    exact h.1
  have h₂ : ‖t + (U - V)‖ ≤ v := by
    change ‖t + (block b σ _ - block b σ _)‖ ≤ v
    rw [← hs.2]
    exact h.2
  unfold doubled
  rw [← smul_sum, ← smul_sum]
  change ‖(2 : ℕ) • U‖ ≤ 2*v ∧ ‖(2 : ℕ) • V‖ ≤ 2*v
  have ha : (2 : ℕ) • U = (t + (U + V)) + (t + (U - V)) := by
    calc
      _ = (2 : ℕ) • t + (2 : ℕ) • U := by rw [ht, zero_add]
      _ = _ := by simp only [two_nsmul]; abel
  have hb : (2 : ℕ) • V = (t + (U + V)) - (t + (U - V)) := by
    rw [two_nsmul]
    abel
  rw [ha, hb, two_mul]
  exact ⟨(norm_add_le _ _).trans (add_le_add h₁ h₂), (norm_sub_le _ _).trans (add_le_add h₁ h₂)⟩

include hp hc ho in
/-- Integer count before dividing by the number of visible inputs. -/
theorem count_bound (σ τ : ι → Bool) (i : ι) (hi : σ i = τ i) (hne : σ ≠ τ)
    (t : C) (ht : (2 : ℕ) • t = 0) {v : ℝ} (hv : 0 ≤ v) :
    (((avoiding (freeSigns (vertical N))).filter (both N σ τ t v)).card : ℝ) ≤
      16 * v^2 * ((∏ i, N i : ℕ) : ℝ)^2 := by
  let J := agreement σ τ
  have hJ : J.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hK : Jᶜ.Nonempty := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
    exact ⟨k,mem_compl.mpr (fun h => hk (mem_filter.mp h).2)⟩
  let p := ∏ i ∈ J, N i
  let q := ∏ i ∈ Jᶜ, N i
  have hm : ((avoiding (freeSigns (vertical N))).filter (both N σ τ t v)).card ≤
      ((univ : Finset (∀ i, Fin (N i))) ×ˢ short p (2*v) ×ˢ short q (2*v)).card := by
    refine card_le_card_of_injOn (tag N σ J) ?_ (tag_injective N hc hp ho σ J).injOn
    intro x hx
    obtain ⟨hx, hb⟩ := mem_filter.mp hx
    have h := split_bound N σ τ t ht x hb
    exact mem_product.mpr ⟨mem_univ _, mem_product.mpr
      ⟨mem_short (prod_pos fun j _ => hp j) (nonzero N hc hp σ x hx J hJ)
        (block_killed N hp σ x J) h.1,
       mem_short (prod_pos fun j _ => hp j) (nonzero N hc hp σ x hx Jᶜ hK)
        (block_killed N hp σ x Jᶜ) h.2⟩⟩
  simp only [card_product, card_univ, Fintype.card_pi, Fintype.card_fin] at hm
  apply (Nat.cast_le.mpr hm).trans
  rw [Nat.cast_mul, Nat.cast_mul]
  have h₂ : 0 ≤ 2*v := by positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (short_card p h₂) (short_card q h₂)
    (by positivity) (by positivity)) (by positivity)).trans_eq ?_
  rw [← show p * q = ∏ i, N i from prod_mul_prod_compl J N, Nat.cast_mul]
  ring

variable (hprime : ∀ i, (N i).Prime)

include hprime ho in
private theorem sample_lower :
    (∏ i, N i) * (∏ i, (N i - 1)) ≤ (avoiding (freeSigns (vertical N))).card := by
  let A := ∀ i, Fin (N i) × Fin (N i - 1)
  have hlt (a : A) (i : ι) : (a i).2.val + 1 < N i := by
    have := (a i).2.isLt
    omega
  have hnd (a : A) (i : ι) : ¬ N i ∣ (a i).2.val + 1 :=
    fun h => (hlt a i).not_ge (Nat.le_of_dvd (by omega) h)
  let f (a : A) (i : ι) : Point (N i) := by
    refine ⟨((a i).1.val, (a i).2.val + 1), mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr (a i).1.isLt, mem_range.mpr (hlt a i)⟩, ?_⟩⟩
    have h := ((hprime i).coprime_iff_not_dvd.mpr (hnd a i)).symm.gcd_eq_one
    rw [h, Nat.gcd_one_right]
  have hf : (univ : Finset A).card ≤ (avoiding (freeSigns (vertical N))).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro a _
      rw [mem_coe, avoiding_iff N (fun i => (hprime i).pos)]
      exact fun i h => hnd a i ((ho i).dvd_of_dvd_mul_left h)
    · intro a _ b _ hab
      funext i
      have he := congrArg Subtype.val (congrFun hab i)
      exact Prod.ext (Fin.ext (congrArg Prod.fst he))
        (Fin.ext (Nat.succ.inj (congrArg Prod.snd he)))
  simpa only [A, card_univ, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin,
    prod_mul_distrib] using hf

include hc hprime ho in
/-- Conditional two-row probability. The vertical radius in the disk
experiment is v = us. Both signs at the pinned index may be negative. -/
theorem probability (σ τ : ι → Bool) (i : ι) (hi : σ i = τ i) (hne : σ ≠ τ)
    (t : C) (ht : (2 : ℕ) • t = 0) {v : ℝ} (hv : 0 ≤ v) :
    freq (avoiding (freeSigns (vertical N))) (both N σ τ t v) ≤
      16 * v^2 * ∏ i, (N i : ℝ) / ((N i : ℝ) - 1) := by
  have pos : ∀ i, 0 < N i := fun i => (hprime i).pos
  have hQ : 0 < ∏ i, N i := prod_pos fun i _ => pos i
  have hD : 0 < ∏ i, (N i - 1) :=
    prod_pos fun i _ => Nat.sub_pos_of_lt (hprime i).one_lt
  have hlow := sample_lower N ho hprime
  unfold freq
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Nat.cast_le.mpr hlow)).trans ?_
  refine (div_le_div_of_nonneg_right (count_bound N hc pos ho σ τ i hi hne t ht hv)
    (by positivity)).trans_eq ?_
  have hp' (i) : (N i : ℝ) - 1 = ((N i - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (pos i), Nat.cast_one]
  simp_rw [hp']
  rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, Nat.cast_mul]
  have hn : ((∏ i, N i : ℕ) : ℝ) ≠ 0 := by positivity
  have hd : ((∏ i, (N i - 1) : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

omit [Fintype ι] in
include hc hprime in
/-- Telescoping upper bound without choosing an enumeration of the primes. -/
theorem ratio (S : Finset ι) :
    (∏ i ∈ S, (N i : ℝ) / ((N i : ℝ) - 1)) ≤ (S.card : ℝ) + 1 := by
  have hinj : Function.Injective N := by
    intro i j he
    by_contra h
    have hcop := (hc h).gcd_eq_one
    rw [he, Nat.gcd_self] at hcop
    exact (hprime j).ne_one hcop
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨i,hi,hmax⟩ := exists_max_image S N hs
    have hcard : S.card ≤ N i - 1 := by
      have h : S.card ≤ (Icc 2 (N i)).card :=
        card_le_card_of_injOn N (fun j hj => mem_Icc.mpr ⟨(hprime j).two_le, hmax j hj⟩) hinj.injOn
      rw [Nat.card_Icc] at h
      omega
    have hl : (S.card : ℝ) ≤ (N i : ℝ) - 1 := by
      have h : S.card + 1 ≤ N i := by
        have := (hprime i).two_le
        omega
      exact le_sub_iff_add_le.mpr (by exact_mod_cast h)
    have hp' : 0 < (N i : ℝ) - 1 :=
      sub_pos.mpr (by exact_mod_cast (hprime i).one_lt)
    rw [← mul_prod_erase _ _ hi]
    refine (mul_le_mul_of_nonneg_left (ih _ (erase_ssubset hi)) (by positivity)).trans ?_
    rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr hs), Nat.cast_one,
      sub_add_cancel, div_mul_eq_mul_div, div_le_iff₀ hp']
    nlinarith

include hc hprime ho in
/-- Any larger ambient number of coordinates can also be used after
conditioning on the free set. -/
theorem probability_le (σ τ : ι → Bool) (i : ι) (hi : σ i = τ i) (hne : σ ≠ τ)
    (t : C) (ht : (2 : ℕ) • t = 0) {v : ℝ} (hv : 0 ≤ v) :
    freq (avoiding (freeSigns (vertical N))) (both N σ τ t v) ≤
      16 * v^2 * (Fintype.card ι + (1 : ℝ)) := by
  rw [← card_univ]
  exact (probability N hc ho hprime σ τ i hi hne t ht hv).trans
    (mul_le_mul_of_nonneg_left (ratio N hc hprime univ) (by positivity))

end

end GrossCrossings.Directional.SignFiberDyadicCRT
