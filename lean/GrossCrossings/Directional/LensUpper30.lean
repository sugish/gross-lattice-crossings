import GrossCrossings.Directional.LensCharts30
import GrossCrossings.Directional.LensCross30
import GrossCrossings.Directional.LensCubeRoot30
import GrossCrossings.Directional.LensGluing30
import GrossCrossings.Directional.LensSegment30
import GrossCrossings.Directional.LensSphere30
import GrossCrossings.Directional.LensTC30
import Mathlib.Logic.Equiv.Fin.Basic

/-! Six motion planners on the scalar quotient of the five-sphere.
Twisting at the antipodal locus keeps the selected segment away from zero. -/
noncomputable section
namespace GrossCrossings.Directional.LensUpper30
open LensSphere30 LensTC30 LensCross30
open LensCubeRoot30 (w)
open LensCharts (α U)
open Topology

abbrev q {n : ℕ} : S n → L n := Quotient.mk _
abbrev pair {n : ℕ} : S n × S n → L n × L n := Prod.map q q

theorem rotate {n : ℕ} (a : C) (x : S n) : q (a • x) = q x :=
  Quotient.sound ⟨a,rfl⟩

def v (x : S 3) : Vec := fun i => x.1 i

theorem cont_v : Continuous v :=
  continuous_pi fun i => (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

theorem unit_v (x : S 3) : ∑ i, star (v x i) * v x i = 1 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x : E 3)
  rw [norm_eq_of_mem_sphere, EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [dotProduct, v, mul_comm] using h

def tag (z : S 3 × S 3) (k : Fin 3) : ℂ := α w * D (v z.1) (v z.2) k

set_option maxHeartbeats 1200000 in
theorem continuous_tag (k : Fin 3) : Continuous (fun z => tag z k) :=
  by
    have hd : Continuous (fun z : S 3 × S 3 => D (v z.1) (v z.2)) :=
      Continuous.comp (f := fun z : S 3 × S 3 => (v z.1, v z.2))
        (g := fun t : Vec × Vec => D t.1 t.2) continuous_D
        ((cont_v.comp continuous_fst).prodMk (cont_v.comp continuous_snd))
    have hk : Continuous (fun z : S 3 × S 3 => D (v z.1) (v z.2) k) :=
      (continuous_apply k).comp hd
    exact continuous_const.mul hk

theorem tag_action (a b : C) (x y : S 3) (k : Fin 3) :
    tag (a • x, b • y) k = α (a⁻¹ * b) * tag (x,y) k := by
  have ha : star (a.val : ℂ) = α a⁻¹ := Complex.conj_rootsOfUnity a.property
  change α w * D ((a.val : ℂ) • v x) ((b.val : ℂ) • v y) k = _
  rw [D_smul _ _ (LensCubeRoot30.star_eq_sq a) (LensCubeRoot30.star_eq_sq b)
    (LensCubeRoot30.pow_three a) (LensCubeRoot30.pow_three b), Pi.smul_apply, smul_eq_mul,
    ha, LensCharts.α_mul, mul_left_comm]
  rfl

abbrev Index := Fin 3 × Fin 2
def V (i : Index) : Set (S 3 × S 3) := {z | tag z i.1 ∈ U i.2}

theorem open_V (i : Index) : IsOpen (V i) :=
  (LensCharts.isOpen_U _).preimage (continuous_tag _)

theorem avoid (i : Index) (z : S 3 × S 3) (hz : z ∈ V i) :
    (z.1 : E 3) ≠ -(z.2 : E 3) := by
  intro h
  have hv : v z.2 = - v z.1 := by
    have h' : (z.2 : E 3) = -(z.1 : E 3) := by rw [h, neg_neg]
    exact congrArg (fun x : E 3 => fun k => x k) h'
  change α w * D (v z.1) (v z.2) i.1 ∈ U i.2 at hz
  rw [hv, D_neg _ (unit_v _)] at hz
  obtain ⟨k,j⟩ := i
  change α w * ![1,0,0] k ∈ U j at hz
  fin_cases k
  · exact LensCubeRoot30.w_ne_one (LensCharts.root j w (by simpa using hz))
  · exact LensCharts.zero_notMem j (by simpa using hz)
  · exact LensCharts.zero_notMem j (by simpa using hz)

/-- An odd, equivariant map into the five-sphere gives six planners.
The paths themselves are constructed in the source sphere. -/
theorem six_of_map {n : ℕ} (f : S n → S 3) (hf : Continuous f)
    (heq : ∀ (c : C) x, f (c • x) = c • f x)
    (hneg : ∀ x y : S n, (x : E n) = -(y : E n) → (f x : E 3) = -(f y : E 3)) :
    Cover (L n) 6 := by
  let W (i : Index) : Set (S n × S n) := (Prod.map f f) ⁻¹' V i
  have hopen (i : Index) : IsOpen (W i) := (open_V i).preimage (hf.prodMap hf)
  have hq := (covering n).isOpenQuotientMap
  have coverage (z : L n × L n) : ∃ i, z ∈ pair '' W i := by
    obtain ⟨x,hx⟩ := (covering n).surjective z.1
    obtain ⟨y,hy⟩ := (covering n).surjective z.2
    have hn := D_ne_zero _ _ (unit_v (f x)) (unit_v (f y))
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
    obtain ⟨j,c,hc⟩ := LensCharts.cover (tag (f x,f y) k)
      (mul_ne_zero (LensCharts.α_ne_zero w) hk)
    refine ⟨(k,j),(x,c • y), ?_, Prod.ext hx ((rotate c y).trans hy)⟩
    change tag (f x,f (c • y)) k ∈ U j
    have h := tag_action 1 c (f x) (f y) k
    rw [one_smul, inv_one, one_mul] at h
    rwa [heq, h]
  have plan (i : Index) : Planner (pair '' W i) := by
    obtain ⟨H,hH,h₀,h₁,he⟩ := LensSegment.exists_segment (E n)
    have hcont : ContinuousOn (q ∘ H) {z | z.1 ∈ W i} :=
      hq.continuous.comp_continuousOn (hH.mono (fun z hz h =>
        avoid i (f z.1.1,f z.1.2) hz (hneg z.1.1 z.1.2 h)))
    have hinv : ∀ x ∈ W i, ∀ y ∈ W i, pair x = pair y →
        ∀ t, (q ∘ H) (x,t) = (q ∘ H) (y,t) := by
      rintro ⟨x,y⟩ hu ⟨x',y'⟩ hv h t
      obtain ⟨a,ha⟩ := Quotient.exact (show q x' = q x from congrArg Prod.fst h.symm)
      obtain ⟨b,hb⟩ := Quotient.exact (show q y' = q y from congrArg Prod.snd h.symm)
      change a • x = x' at ha
      change b • y = y' at hb
      subst x' y'
      change tag (f (a • x),f (b • y)) i.1 ∈ U i.2 at hv
      change tag (f x,f y) i.1 ∈ U i.2 at hu
      rw [heq, heq, tag_action] at hv
      have hab := inv_mul_eq_one.mp (LensCharts.unique i.2 (tag (f x,f y) i.1) hu _ hv)
      subst b
      have hseg : H ((a • x,a • y),t) = a • H ((x,y),t) :=
        Subtype.ext (he (scalarIso a) x y t)
      exact ((congrArg q hseg).trans (rotate _ _)).symm
    obtain ⟨F,hF,hs⟩ := LensGluing30.glue pair (hq.prodMap hq) _ (hopen i) _
      hcont hinv
    refine ⟨F,hF,?_,?_⟩
    · rintro ⟨_,⟨x,y⟩,hm,rfl⟩
      exact (hs _ (x,y) hm rfl).trans (congrArg q (h₀ x y))
    · rintro ⟨_,⟨x,y⟩,hm,rfl⟩
      exact (hs _ (x,y) hm rfl).trans (congrArg q (h₁ x y))
  let e : Index ≃ Fin 6 := finProdFinEquiv
  refine ⟨fun k => pair '' W (e.symm k),
    fun k => (hq.prodMap hq).isOpenMap _ (hopen _), fun k => plan _, fun z => ?_⟩
  obtain ⟨i,hi⟩ := coverage z
  exact ⟨e i, by simpa using hi⟩

theorem six : Cover (L 3) 6 :=
  six_of_map id continuous_id (fun _ _ => rfl) (fun _ _ h => h)

theorem upper : tc (L 3) ≤ (5 : ℕ) := tc_le_iff.mpr six

end GrossCrossings.Directional.LensUpper30
