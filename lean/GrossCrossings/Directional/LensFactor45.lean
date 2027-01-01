import GrossCrossings.Directional.LensLiftSteps44
import GrossCrossings.Directional.LensJoinContract43
import GrossCrossings.Directional.LensJoinBand41
import GrossCrossings.Directional.LensRadialFrame42
import GrossCrossings.Directional.LensFramePaste42
import GrossCrossings.Directional.LensProject41

/-! # The two pure terms of the primary comparison

The denominator on one join is an elementary symmetric polynomial in the
slot masses.  Its zero set is exactly the skeleton below the threshold.
Restricting a product frame along a fixed vertex supplies both single-factor
frames, with opposite characters.  The north locus of the scalar map is
the zero locus of the original vector, also after pulling to the product.
-/

noncomputable section
namespace GrossCrossings.Directional.LensFactor45

open LensSphere31 LensJoinDim41 LensJoinAction41 LensJoinBand41
open LensFactorLift42 LensPowerSteps43 LensNormalize39 LensProject41
open LensRadial42 LensFramePaste42 LensLiftSteps44 LensProductDomain43 LensBased44

variable {p N m n c : ℕ} [Fintype (C p)]

def mass (x : J p N) (i : Fin N) : ℝ := ∑ g, x.val i g

theorem mass_nonneg (x : J p N) (i : Fin N) : 0 ≤ mass x i :=
  Finset.sum_nonneg fun g _ => x.property.nonneg i g

theorem mass_act (a : C p) (x : J p N) (i : Fin N) :
    mass (act a x) i = mass x i :=
  Equiv.sum_comp (Equiv.mulLeft a⁻¹) (x.val i)

/-- Include a monomial for every choice of k+1 slots. -/
def radius (k : ℕ) (x : J p N) : ℝ :=
  ∑ I ∈ Finset.univ.powersetCard (k+1), ∏ i ∈ I, mass x i

theorem continuous_radius (k : ℕ) : Continuous (radius (p := p) (N := N) k) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun i _ =>
    continuous_finsetSum _ fun g _ => (continuous_apply g).comp
      ((continuous_apply i).comp continuous_subtype_val)

theorem radius_nonneg (k : ℕ) (x : J p N) : 0 ≤ radius k x :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun i _ => mass_nonneg x i

theorem radius_act (k : ℕ) (a : C p) (x : J p N) :
    radius k (act a x) = radius k x := by
  simp only [radius, mass_act]

theorem radius_zero (k : ℕ) (x : J p N) : radius k x = 0 ↔ dim x.val < k := by
  have hc := dim_add_one x.property
  constructor
  · intro h
    by_contra! he
    obtain ⟨I,hI,hcI⟩ := Finset.exists_subset_card_eq
      (show k+1 ≤ (active x.val).card by omega)
    have hm : I ∈ Finset.univ.powersetCard (k+1) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hcI⟩
    have hp : 0 < ∏ i ∈ I, mass x i :=
      Finset.prod_pos fun i hi => mem_active.mp (hI hi)
    exact (hp.trans_le (Finset.single_le_sum
      (f := fun S => ∏ i ∈ S, mass x i)
      (fun _ _ => Finset.prod_nonneg fun i _ => mass_nonneg x i) hm)).ne' h
  · intro h
    apply Finset.sum_eq_zero
    intro I hi
    have hn : ¬ I ⊆ active x.val := by
      intro hs
      have := Finset.card_le_card hs
      have := (Finset.mem_powersetCard.mp hi).2
      omega
    obtain ⟨i,hiI,hi'⟩ := Finset.not_subset.mp hn
    exact Finset.prod_eq_zero hiI (le_antisymm
      (le_of_not_gt (fun hp => hi' (mem_active.mpr hp))) (mass_nonneg x i))

/-- A stereographic endpoint is north exactly at a zero of the vector. -/
theorem north_iff {u : E n} {r : ℝ} (hp : 0 ≤ r) (hn : r = 0 → u ≠ 0) :
    H u r 1 = (0,1) ↔ u = 0 := by
  have hD := (D_pos hp hn 1).ne'
  constructor
  · intro he
    have ht := congrArg Prod.snd he
    change (d r 1 ^ 2 - normSq (v u 1, 0)) / D u r 1 = 1 at ht
    rw [div_eq_iff hD, one_mul, D] at ht
    simp only [normSq, v, show (1 : unitInterval).val = 1 from rfl, one_smul] at ht
    exact norm_eq_zero.mp (by nlinarith)
  · rintro rfl
    have hr : r ≠ 0 := fun h => hn h rfl
    simp [H, D, d, v, normSq, hr]

/-- The left factor is the dual line. -/
def χ (side : Bool) (a : C p) : C p := if side then a⁻¹ else a

abbrev High (p N m n : ℕ) [Fintype (C p)] :=
  ↥((A (2*n-2))ᶜ : Set (X p N m))

/-- A linear coordinate change on the open band, cancelling the relevant
single-factor character. -/
structure Coordinates (p N m n : ℕ) [Fintype (C p)] (side : Bool) where
  T : High p N m n → (E n ≃ₗ[ℂ] E n)
  cont : Continuous (fun z : High p N m n × E n => T z.1 z.2)
  cancel : ∀ (a : C p) (x y : High p N m n), y.val = translate a x.val →
    ∀ v, T y (((χ side a).val : ℂ) • v) = T x v

omit [Fintype (C p)] in
private theorem cancel_smul {S T : E n ≃ₗ[ℂ] E n} (a : C p)
    (h : ∀ v, T v = ((a⁻¹).val : ℂ) • S v) (v : E n) :
    T ((a.val : ℂ) • v) = S v := by
  rw [map_smul, h, smul_smul]
  have he : (a.val : ℂ) * ((a⁻¹).val : ℂ) = 1 := by
    change ((a * a⁻¹).val : ℂ) = 1
    rw [mul_inv_cancel]
    rfl
  rw [he, one_smul]

/-- Hold the second join at a vertex.  The frame and its inverse transform
by opposite characters, so the same slice suffices for both factors. -/
theorem coordinates (hN : 1 < N) (hm : m ≤ 2*n+2*c-1)
    (hF : LensChart37.Frame (bandAct p N n c) n) (side : Bool) :
    Nonempty (Coordinates p N m n side) := by
  obtain ⟨e,he,_⟩ := LensJoinContract43.contract p N 0 hN
  let j : High p N m n → Band p N n c := fun x =>
    ⟨(x.val.val,e),by
      change 2*n-1 ≤ LensFlag37.faceDim (arr x.val.val) + LensFlag37.faceDim (arr e) ∧
        LensFlag37.faceDim (arr x.val.val) + LensFlag37.faceDim (arr e) ≤ 2*n+2*c-1
      rw [faceDim_arr, faceDim_arr, he, add_zero]
      have h : ¬ dim x.val.val.val ≤ 2*n-2 := x.property
      have := x.val.property
      omega⟩
  have hj : Continuous j :=
    ((continuous_subtype_val.comp continuous_subtype_val).prodMk continuous_const).subtype_mk _
  have heq (a : C p) (x y : High p N m n) (hy : y.val = translate a x.val) :
      j y = bandAct p N n c a 1 (j x) := by
    apply Subtype.ext
    change (y.val.val,e) = (act a x.val.val,act 1 e)
    rw [hy, act_one]
    rfl
  obtain ⟨T,hT,hi,h₁,h₂⟩ := LensRadialFrame42.linear_frame hF
  cases side
  · refine ⟨fun x => T (j x), hT.comp ((hj.comp continuous_fst).prodMk continuous_snd), ?_⟩
    intro a x y hy
    apply cancel_smul
    intro v
    rw [heq a x y hy,h₁,mul_one]
    rfl
  · refine ⟨fun x => (T (j x)).symm, hi.comp ((hj.comp continuous_fst).prodMk continuous_snd), ?_⟩
    intro a x y hy
    apply cancel_smul
    intro v
    rw [heq a x y hy,h₂,inv_one,one_mul]
    simp [χ]

variable {side : Bool} (U : Coordinates p N m n side) (u : X p N m → E n)

def endpoint (x : X p N m) : E n × ℝ := H (u x) (radius (2*n) x.val) 1

def term : X p N m → E n × ℝ := paste (endpoint u) (fun x => radial (U.T x))

variable (hn : 0 < n) (hu : Continuous u)
    (he : ∀ (a : C p) x, u (translate a x) = ((χ side a).val : ℂ) • u x)
    (hl : ∀ x, dim x.val.val < 2*n → u x ≠ 0)

include hl in
theorem endpoint_south (x : X p N m) : endpoint u x = (0,-1) ↔ dim x.val.val < 2*n := by
  rw [endpoint,H_south_iff (radius_nonneg _ _) (fun h => hl x ((radius_zero _ _).mp h)),
    radius_zero, and_iff_right rfl]

include hn hl in
theorem endpoint_low (x : X p N m) (hx : x ∈ A (2*n-2)) : endpoint u x = (0,-1) := by
  change dim x.val.val ≤ 2*n-2 at hx
  exact (endpoint_south u hl x).mpr (by omega)

include hn hl in
theorem term_south (x : X p N m) : term U u x = (0,-1) ↔ dim x.val.val < 2*n :=
  (south_iff (endpoint u) _ (endpoint_low u hn hl)
    (fun y => norm_radial (U.T y)) x).trans (endpoint_south u hl x)

include hn hl in
theorem term_north (x : X p N m) : term U u x = (0,1) ↔ u x = 0 := by
  have hA := endpoint_low u hn hl
  have hnorm (y : High p N m n) := norm_radial (U.T y)
  have hv : (term U u x).1 = 0 ↔ (endpoint u x).1 = 0 := by
    rw [← norm_eq_zero, term, norm_fst_paste _ _ hA hnorm, norm_eq_zero]
  have hw : (term U u x).2 = (endpoint u x).2 := snd_paste _ _ hA _
  have hh : term U u x = (0,1) ↔ endpoint u x = (0,1) := by
    rw [Prod.ext_iff, Prod.ext_iff, hw]
    exact and_congr_left' hv
  exact hh.trans (north_iff (radius_nonneg _ _) (fun h => hl x ((radius_zero _ _).mp h)))

variable [NeZero p]

include hn hu he hl in
theorem good : Good (2*n) (term U u) := by
  have hA := endpoint_low u hn hl
  have hnorm (y : High p N m n) := norm_radial (U.T y)
  have hz (x : X p N m) (h : radius (2*n) x.val = 0) : u x ≠ 0 :=
    hl x ((radius_zero _ _).mp h)
  have hc : Continuous (endpoint u) :=
    continuous_H hu ((continuous_radius _).comp continuous_subtype_val) continuous_const
      (fun _ => radius_nonneg _ _) hz
  refine ⟨continuous_paste _ _ hA hnorm (closed_A _) hc (continuous_radial U.cont), ?_, ?_,
    fun x hx => (term_south U u hn hl x).mpr hx⟩
  · intro x
    exact (normSq_paste _ _ hA hnorm x).trans (normSq_H (radius_nonneg _ _) (hz x) 1)
  · intro a x
    by_cases hx : x ∈ A (2*n-2)
    · rw [term, paste_of_mem _ _ (translate_mem a hx), paste_of_mem _ _ hx]
    have hy : translate a x ∉ A (2*n-2) := by
      change ¬ dim (act a x.val).val ≤ 2*n-2
      rw [dim_act]
      exact hx
    have hw : endpoint u (translate a x) =
        (((χ side a).val : ℂ) • (endpoint u x).1, (endpoint u x).2) := by
      change H (u (translate a x)) (radius (2*n) (act a x.val)) 1 = _
      rw [he, radius_act]
      exact H_smul (norm_scalar _) _ _ _
    rw [term, paste_of_notMem _ _ hy, paste_of_notMem _ _ hx, hw]
    refine Prod.ext ?_ rfl
    change radial (U.T ⟨_,hy⟩) (((χ side a).val : ℂ) • (endpoint u x).1) =
      radial (U.T ⟨_,hx⟩) (endpoint u x).1
    rw [radial, radial, U.cancel a ⟨_,hx⟩ ⟨_,hy⟩ rfl, norm_smul, norm_scalar, one_mul]

/-- Construct a pure representative with the prescribed vector's exact zero
locus, using only the product band frame and nonvanishing below 2n. -/
theorem pureTerm (hN : 1 < N) (hm : m ≤ 2*n+2*c-1)
    (hF : LensChart37.Frame (bandAct p N n c) n) (hn : 0 < n) (side : Bool)
    (u : X p N m → E n) (hu : Continuous u)
    (he : ∀ (a : C p) x, u (translate a x) = ((χ side a).val : ℂ) • u x)
    (hl : ∀ x, dim x.val.val < 2*n → u x ≠ 0) :
    ∃ f : X p N m → E n × ℝ, Good (2*n) f ∧
      (∀ x, f x = (0,1) ↔ u x = 0) ∧ (∀ x, f x = (0,-1) ↔ dim x.val.val < 2*n) := by
  obtain ⟨V⟩ := coordinates hN hm hF side
  exact ⟨term V u, good V u hn hu he hl, term_north V u hn hl, term_south V u hn hl⟩

#print axioms pureTerm
#print axioms good
#print axioms term_south
#print axioms term_north
#print axioms coordinates
#print axioms continuous_radius
#print axioms radius_zero
#print axioms north_iff

end GrossCrossings.Directional.LensFactor45
