import GrossCrossings.Directional.SourceMassSlice
import GrossCrossings.Directional.DiagonalBlock
import GrossCrossings.Directional.BlockUnitCRT

/-!
# Single-block collision counts on all cofactor moduli

Isolate v = ±w before applying the kernel-product estimate. These two
graphs contribute at most twice the vector count independently of the
number of divisors. Every remaining pair maps injectively to a pair of
nonzero points in one of the two-dimensional congruence kernels.
-/

namespace GrossCrossings.Directional.SourceMass

open Diagonal ReturnArithmetic Finset TwinMinima ShortSliceTwin

variable {a b u i j : ℤ} {D M U H L d : ℕ} {V₀ : Finset Vec}

theorem primitive_equiv :
    Primitive a b u ↔ BlockUnit.Primitive a b u := by
  constructor
  · intro hp
    let g := a.natAbs.gcd b.natAbs
    let n := g.gcd u.natAbs
    have hz (z : ℤ) (h : n ∣ z.natAbs) : (n : ℤ) ∣ z :=
      Int.natAbs_dvd_natAbs.mp (by simpa using h)
    have ha := (Nat.gcd_dvd_left g u.natAbs).trans (Nat.gcd_dvd_left ..)
    have hb := (Nat.gcd_dvd_left g u.natAbs).trans (Nat.gcd_dvd_right ..)
    have hn := hp (n : ℤ) (hz _ ha) (hz _ hb) (hz _ (Nat.gcd_dvd_right ..))
    have h1 : n ∣ 1 := by simpa using Int.natAbs_dvd_natAbs.mpr hn
    exact Nat.dvd_one.mp h1
  intro hp z ha hb hu
  have h := Nat.dvd_gcd (Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ha)
    (Int.natAbs_dvd_natAbs.mpr hb)) (Int.natAbs_dvd_natAbs.mpr hu)
  rw [show _ = 1 from hp.gcd_eq_one] at h
  exact Int.natAbs_dvd_natAbs.mp (by simpa using h)

private def pairs (a b u : ℤ) (d U r : ℕ) :=
  points a b u r U ×ˢ points a b u (d/r : ℕ) U

private def splitPair (p : Vec × Vec) := (p.1-p.2,p.1+p.2)

private theorem injective : Function.Injective splitPair := by
  rintro ⟨⟨x,y⟩,⟨z,t⟩⟩ ⟨⟨x',y'⟩,⟨z',t'⟩⟩ h
  simp [splitPair, Prod.ext_iff] at h ⊢
  omega

/-- Bound on the support of the two nonzero coordinates. -/
def Short (V₀ : Finset Vec) (U : ℕ) : Prop :=
  ∀ v ∈ V₀, ∀ t ∈ V₀, size (v-t) ≤ U ∧ size (v+t) ≤ U

theorem split_forms (hd : 0 < d) (hdm : (d:ℤ) ∣ minor a b u)
    (hc : IsCoprime (minor a b u) (form a b u i j)) (hV : Short V₀ U) :
    (forms V₀ a b u d).card ≤ 2*V₀.card +
      ∑ r ∈ d.divisors, (points a b u r U).card * (points a b u (d/r : ℕ) U).card := by
  let f := pairs a b u d U
  let P := V₀.image fun v => splitPair (v,v)
  let N := V₀.image fun v => splitPair (v,-v)
  have hs : (forms V₀ a b u d).image splitPair ⊆ (P ∪ N) ∪ d.divisors.biUnion f := by
    intro z hz
    obtain ⟨⟨v,t⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨h₀,he⟩ := mem_filter.mp h
    obtain ⟨hv,ht⟩ := mem_product.mp h₀
    by_cases hm : v - t = 0
    · have ht' : t = v := (sub_eq_zero.mp hm).symm
      subst t
      exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hv))
    by_cases hp : v + t = 0
    · have ht' : t = -v := eq_neg_of_add_eq_zero_left ((add_comm t v).trans hp)
      subst t
      exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hv))
    have hs := form_to_squares (i := i) (j := j) hdm he
    obtain ⟨r,hr,h₁,h₂⟩ := square_split hd hs
    have hr' := (Nat.mem_divisors.mp hr).1
    have hx : (r : ℤ) ∣ minor a b u :=
      dvd_trans (by exact_mod_cast hr' : (r : ℤ) ∣ (d : ℤ)) hdm
    have hy : ((d/r : ℕ) : ℤ) ∣ minor a b u :=
      dvd_trans (by exact_mod_cast Nat.div_dvd_of_dvd hr' :
        ((d/r : ℕ) : ℤ) ∣ (d : ℤ)) hdm
    have hsub : (r:ℤ) ∣ pairing a b u i j (v-t).1 (v-t).2 := by
      rw [show pairing a b u i j (v-t).1 (v-t).2 =
        pairing a b u i j v.1 v.2 - pairing a b u i j t.1 t.2 by
        simp only [pairing, Prod.fst_sub, Prod.snd_sub]; ring]
      exact h₁
    have hadd : ((d/r : ℕ) : ℤ) ∣ pairing a b u i j (v+t).1 (v+t).2 := by
      rw [show pairing a b u i j (v+t).1 (v+t).2 =
        pairing a b u i j v.1 v.2 + pairing a b u i j t.1 t.2 by
        simp only [pairing, Prod.fst_add, Prod.snd_add]; ring]
      exact h₂
    obtain ⟨h₃,h₄⟩ := hV v hv t ht
    exact mem_union_right _ (mem_biUnion.mpr ⟨r,hr,mem_product.mpr
      ⟨mem_points.mpr ⟨h₃,hm,DiagonalEigen.adj_divisibility hc hx hsub⟩,
       mem_points.mpr ⟨h₄,hp,DiagonalEigen.adj_divisibility hc hy hadd⟩⟩⟩)
  rw [← card_image_of_injective _ injective, two_mul]
  refine (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) ?_))
  simpa only [f, pairs, card_product] using (card_biUnion_le (s := d.divisors) (t := f))

theorem cost_nonneg (D M U H L : ℕ) :
    0 ≤ sliceCost D M U H L := by unfold sliceCost; positivity

/-- The trivial graph is charged once, the kernel cost once per
divisor. All constants and exponents are explicit. -/
theorem forms_bound (hg : Regular a b u D M U H L)
    (hD : Odd D) (hd : d ∈ D.divisors) (hL : 0 < L) (hV : Short V₀ U) :
    (d : ℝ) * (forms V₀ a b u d).card ≤
      d * (2*(V₀.card : ℝ)) + D.divisors.card * sliceCost D M U H L := by
  have hm : minor a b u = D := hg.det
  have hd' := (Nat.mem_divisors.mp hd).1
  have hdm : (d:ℤ) ∣ minor a b u := by rw [hm]; exact_mod_cast hd'
  obtain ⟨i,j,hc⟩ := BlockUnit.exists_unit (primitive_equiv.mp hg.prim) hD
  rw [← hm] at hc
  have ht := split_forms (Nat.pos_of_mem_divisors hd) hdm hc hV
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (Nat.cast_nonneg d : (0:ℝ) ≤ d)).trans ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, Nat.cast_sum, mul_sum]
  refine add_le_add le_rfl ?_
  have hsub : d.divisors ⊆ D.divisors := by
    intro r hr
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hr).1.trans hd', (Nat.mem_divisors.mp hd).2⟩
  calc
    _ ≤ ∑ _r ∈ d.divisors, sliceCost D M U H L := by
      refine sum_le_sum fun r hr => ?_
      have hr' := (Nat.mem_divisors.mp hr).1
      have hq := Nat.mul_div_cancel' hr'
      have hq₀ : 0 < d/r := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) hr')
        (Nat.pos_of_mem_divisors hr)
      have he : (r:ℤ) * ((d/r:ℕ):ℤ) ∣ (D:ℤ) :=
        by exact_mod_cast (show r*(d/r) ∣ D by rw [hq]; exact hd')
      have hD₀ := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
      have hl := slice_product hg (by exact_mod_cast Nat.pos_of_mem_divisors hr)
        (by exact_mod_cast hq₀) (by exact_mod_cast hD₀) (by exact_mod_cast hL) he
      rw [Nat.cast_mul, show (d:ℝ) = (r:ℝ)*((d/r : ℕ):ℝ) by exact_mod_cast hq.symm]
      simpa only [Int.cast_natCast] using hl
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (cost_nonneg ..)

end GrossCrossings.Directional.SourceMass
