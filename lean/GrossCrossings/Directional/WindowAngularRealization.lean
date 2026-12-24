import GrossCrossings.Directional.WindowVoronoiGram
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Realization of angular data

The angular inequalities determine the exact range of the three lengths
and cosines, including boundary points admitting nonunique minima.
-/

namespace GrossCrossings.Directional.WindowVoronoi

open scoped RealInnerProductSpace
open Module ThreeSaturation

noncomputable section

private def xyz (x y z : ℝ) : Space := WithLp.toLp 2 ![x,y,z]

private theorem dot_xyz (x y z X Y Z : ℝ) :
    ⟪xyz x y z,xyz X Y Z⟫ = x*X+y*Y+z*Z := by
  simp [PiLp.inner_apply, xyz, Fin.sum_univ_three, RCLike.inner_apply, mul_comm]

private theorem norm_xyz {x y z t : ℝ} (ht : 0 < t) (hs : x^2+y^2+z^2 = t^2) :
    ‖xyz x y z‖ = t := by
  rw [← sq_eq_sq₀ (norm_nonneg _) ht.le, ← real_inner_self_eq_norm_sq, dot_xyz]
  simpa only [sq] using hs

variable {R S c α β : ℝ}

theorem angularDomain.columns (h : angularDomain R S c α β)
    {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    ∃ u v a : Space, ‖u‖ = r ∧ ‖v‖ = s ∧ ‖a‖ = t ∧
      cosine u v = c ∧ cosine u a = α ∧ cosine v a = β := by
  obtain ⟨_,hR,_,_,hc,hcr,hg,_⟩ := h
  have hd : 0 < 1-c^2 := by
    have hle : c ≤ 1/2 := by linarith only [hR,hcr]
    linarith only [mul_le_mul hle hle hc (by norm_num)]
  let J := Real.sqrt (1-c^2)
  let K := Real.sqrt (gram c α β)
  have hj : 0 < J := Real.sqrt_pos.mpr hd
  have ej : J^2 = 1-c^2 := Real.sq_sqrt hd.le
  have ek : K^2 = gram c α β := Real.sq_sqrt hg.le
  let u := xyz r 0 0
  let v := xyz (s*c) (s*J) 0
  let a := xyz (t*α) (t*(β-c*α)/J) (t*K/J)
  have hu : ‖u‖ = r := norm_xyz hr (by ring)
  have hv : ‖v‖ = s := norm_xyz hs (by rw [mul_pow, mul_pow, ej]; ring)
  have ha : ‖a‖ = t := by
    apply norm_xyz ht
    field_simp
    ring_nf
    rw [ej,ek]
    unfold gram
    ring
  refine ⟨u,v,a,hu,hv,ha,?_,?_,?_⟩
  · rw [cosine, hu, hv, dot_xyz]
    field_simp
    ring
  · rw [cosine, hu, ha, dot_xyz]
    field_simp
    ring
  · rw [cosine, hv, ha, dot_xyz]
    field_simp
    ring

variable {u v a : Space} {L : Submodule ℤ Space}

private theorem int_norm (m : ℤ) (hm : m ≠ 0) : (1:ℝ) ≤ (m:ℝ)^2 := by
  have h : 0 < m^2 := sq_pos_of_ne_zero hm
  have he : 1 ≤ m^2 := by omega
  exact_mod_cast he

/-- A reduced planar basis gives the first two successive minima. -/
private theorem reduced_pair (hu : u ∈ L) (hv : v ∈ L)
    (hi : LinearIndependent ℝ ![u,v]) (ho : ‖u‖ ≤ ‖v‖)
    (hd : 0 ≤ ⟪u,v⟫) (hr : 2 * ⟪u,v⟫ ≤ ‖u‖^2)
    (hg : ∀ x ∈ L, ∃ m n : ℤ, x = m • u + n • v) :
    Frame L u v := by
  have hs := hr.trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ho)
  have hn (m n : ℤ) (hne : n ≠ 0) : ‖v‖ ≤ ‖m • u + n • v‖ := by
    have hp : 0 < m^2 + m*n + n^2 := by
      nlinarith only [sq_nonneg (2*m+n),sq_pos_of_ne_zero hne]
    have he : 1 ≤ m^2 + m*n + n^2 := by omega
    have hf : (1:ℝ) ≤ (m:ℝ)^2 + m*n + (n:ℝ)^2 := by exact_mod_cast he
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, norm_add_sq_real,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    linarith only [mul_nonneg (sq_nonneg (m:ℝ)) (sub_nonneg.mpr hr),
      mul_nonneg (sub_nonneg.mpr (int_norm n hne)) (sub_nonneg.mpr hs),
      mul_nonneg hd (sub_nonneg.mpr hf)]
  refine ⟨hu,hv,hi,?_,?_⟩
  · intro x hx hx0
    obtain ⟨m,n,rfl⟩ := hg x hx
    by_cases h : n = 0
    · subst n
      rw [zero_smul, add_zero] at hx0 ⊢
      have hm : m ≠ 0 := by intro he; apply hx0; rw [he,zero_smul]
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [norm_zsmul ℝ, Real.norm_eq_abs, mul_pow, sq_abs]
      exact le_mul_of_one_le_left (sq_nonneg _) (int_norm m hm)
    exact ho.trans (hn m n h)
  · intro x hx hxind
    obtain ⟨m,n,rfl⟩ := hg x hx
    apply hn
    intro h
    subst n
    rw [zero_smul, add_zero] at hxind
    have he := (LinearIndependent.pair_iff.mp hxind) (-(m:ℝ)) 1 (by
      rw [one_smul, neg_smul, Int.cast_smul_eq_zsmul, neg_add_cancel])
    exact one_ne_zero he.2

private theorem triple_indep (hr : 0 < ‖u‖) (hs : 0 < ‖v‖) (ht : 0 < ‖a‖)
    (h : angularDomain R S (cosine u v) (cosine u a) (cosine v a))
    (x y z : ℝ) (he : x • u + y • v + z • a = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  by_contra! hf
  have hne : x*‖u‖ ≠ 0 ∨ y*‖v‖ ≠ 0 ∨ z*‖a‖ ≠ 0 := by
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · exact .inr (.inr (mul_ne_zero (hf hx hy) ht.ne'))
      exact .inr (.inl (mul_ne_zero hy hs.ne'))
    exact .inl (mul_ne_zero hx hr.ne')
  have hp := positive_definite h _ _ _ hne
  have hz : 0 < ‖x • u + y • v + z • a‖^2 := by
    rw [norm_add_sq_real,norm_add_sq_real,inner_add_left]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
      real_inner_smul_right]
    unfold cosine at hp
    field_simp at hp
    linarith only [hp]
  rw [he, norm_zero] at hz
  norm_num at hz


/-- The angular inequalities suffice on the lattice generated by the three
vectors. No prior minimality or primitivity assumption is used. -/
theorem shortest_of_domain (hr : 0 < ‖u‖) (hs : 0 < ‖v‖) (ht : 0 < ‖a‖)
    (h : angularDomain (‖u‖ / ‖v‖) (‖v‖ / ‖a‖)
      (cosine u v) (cosine u a) (cosine v a)) :
    Shortest (Submodule.span ℤ ({a,u,v} : Set Space)) u v a := by
  let M := Submodule.span ℤ ({a,u,v} : Set Space)
  let P := Submodule.span ℝ ({u,v} : Set Space)
  have hi : LinearIndependent ℝ ![u,v] := by
    apply LinearIndependent.pair_iff.mpr
    intro x y he
    have hi := triple_indep hr hs ht h x y 0 (by rw [he, zero_smul, add_zero])
    exact ⟨hi.1,hi.2.1⟩
  have ha : a ∉ P := by
    intro hh
    obtain ⟨x,y,he⟩ := Submodule.mem_span_pair.mp hh
    have hi := triple_indep hr hs ht h x y (-1) (by rw [he, neg_one_smul, add_neg_cancel])
    exact neg_ne_zero.mpr one_ne_zero hi.2.2
  have hg (x : Space) (hx : x ∈ M) : ∃ k m n : ℤ, x = k • a + (m • u + n • v) := by
    obtain ⟨k,y,hy,rfl⟩ := Submodule.mem_span_insert.mp hx
    obtain ⟨m,n,rfl⟩ := Submodule.mem_span_pair.mp hy
    exact ⟨k,m,n,rfl⟩
  have hu : u ∈ P := Submodule.subset_span (by simp)
  have hv : v ∈ P := Submodule.subset_span (by simp)
  have hp (x : Space) (hx : x ∈ plane M u v) : ∃ m n : ℤ, x = m • u + n • v := by
    obtain ⟨k,m,n,rfl⟩ := hg x hx.1
    have hy : m • u + n • v ∈ P :=
      P.add_mem (Submodule.smul_of_tower_mem P m hu) (Submodule.smul_of_tower_mem P n hv)
    have hk : (k:ℝ) • a ∈ P := by
      rw [Int.cast_smul_eq_zsmul]
      simpa only [add_sub_cancel_right] using P.sub_mem hx.2 hy
    by_cases hk0 : k = 0
    · exact ⟨m,n,by rw [hk0,zero_smul,zero_add]⟩
    have hkr : (k:ℝ) ≠ 0 := by exact_mod_cast hk0
    exact (ha (by simpa only [inv_smul_smul₀ hkr] using P.smul_mem (k:ℝ)⁻¹ hk)).elim
  obtain ⟨_,hR,_,hS,hc,hcr,_,hf⟩ := h
  have ho := (div_le_one hs).mp hR
  have ht' := (div_le_one ht).mp hS
  have hd : 0 ≤ ⟪u,v⟫ := by
    simpa only [zero_mul] using (le_div_iff₀ (mul_pos hr hs)).mp hc
  have hb : 2 * ⟪u,v⟫ ≤ ‖u‖^2 := by
    unfold cosine at hcr
    field_simp at hcr
    linarith only [hcr]
  have hdu : ⟪u,v⟫ ≤ ‖u‖^2 := by linarith only [hb,hd]
  have hdv := hdu.trans ((sq_le_sq₀ hr.le hs.le).mpr ho)
  have hp' : Frame (plane M u v) u v :=
    reduced_pair ⟨Submodule.subset_span (by simp),hu⟩
      ⟨Submodule.subset_span (by simp),hv⟩ hi ho hd hb hp
  let z := P.starProjection a
  let w := a-z
  have hz : z ∈ P := P.starProjection_apply_mem a
  have hw : ∀ y ∈ P, ⟪w,y⟫ = 0 :=
    (Submodule.mem_orthogonal' P w).mp (P.sub_starProjection_mem_orthogonal a)
  have he : a = z+w := by unfold w; abel
  have hc' : Completion M u v z w := by
    refine ⟨hp',(cell_iff_bounds hr hs ht hd hdu hdv hz he (hw u hu) (hw v hv)).mpr hf,
      hw u hu,hw v hv,?_,?_,?_⟩
    · intro hw0
      apply ha
      rwa [he, hw0, add_zero]
    · rw [← he]
      exact Submodule.subset_span (by simp)
    · rw [← he]
      exact hg
  change Shortest M u v a
  rw [he] at ht' ⊢
  exact ⟨hc'.ambient_iff.mpr ht',hc'.top,hc'.top_out,hc'.off_plane_le ht'⟩

/-- The span of a realized triple is the integral span of a real basis. -/
private theorem span_is_basis (h : Shortest L u v a) :
    ∃ b : Basis (Fin 3) ℝ Space, Submodule.span ℤ (Set.range b) = L := by
  let b := basisOfLinearIndependentOfCardEqFinrank h.independent finrank_euclideanSpace.symm
  have hb : ⇑b = (Fin.cons a ![u,v] : Fin 3 → Space) :=
    coe_basisOfLinearIndependentOfCardEqFinrank h.independent _
  exact ⟨b,by rw [hb]; exact h.integral_span⟩

/-- Every angular point occurs for a shortest triple in a unimodular
Euclidean lattice, including points on the closed reduction faces. -/
theorem angularDomain.realize (h : angularDomain R S c α β) :
    ∃ (b : Basis (Fin 3) ℝ Space) (u v a : Space),
      ZLattice.covolume (Submodule.span ℤ (Set.range b)) = 1 ∧
      Shortest (Submodule.span ℤ (Set.range b)) u v a ∧
      ‖u‖ / ‖v‖ = R ∧ ‖v‖ / ‖a‖ = S ∧ cosine u v = c ∧
      cosine u a = α ∧ cosine v a = β := by
  have hR := h.1
  have hS := h.2.2.1
  have hg := h.2.2.2.2.2.2.1
  let K := Real.sqrt (gram c α β)
  have hk : 0 < K := Real.sqrt_pos.mpr hg
  have he : K^2 = gram c α β := Real.sq_sqrt hg.le
  let t := ((R*S^2*K)⁻¹)^((↑(3:ℕ):ℝ)⁻¹)
  have hinv : 0 < (R*S^2*K)⁻¹ := by positivity
  have ht : 0 < t := Real.rpow_pos_of_pos hinv _
  have ht3 : t^3 = (R*S^2*K)⁻¹ := Real.rpow_inv_natCast_pow hinv.le (by decide)
  obtain ⟨u,v,a,hu,hv,ha,huv,hua,hva⟩ :=
    h.columns (mul_pos hR (mul_pos hS ht)) (mul_pos hS ht) ht
  have hr : 0 < ‖u‖ := hu.symm ▸ mul_pos hR (mul_pos hS ht)
  have hs : 0 < ‖v‖ := hv.symm ▸ mul_pos hS ht
  have ha' : 0 < ‖a‖ := ha.symm ▸ ht
  have h₁ : ‖u‖ / ‖v‖ = R := by rw [hu,hv,mul_div_cancel_right₀ _ (mul_pos hS ht).ne']
  have h₂ : ‖v‖ / ‖a‖ = S := by rw [hv,ha,mul_div_cancel_right₀ _ ht.ne']
  have hm := shortest_of_domain hr hs ha' (by rwa [h₁,h₂,huv,hua,hva])
  obtain ⟨b,hb⟩ := span_is_basis hm
  rw [← hb] at hm
  refine ⟨b,u,v,a,?_,hm,h₁,h₂,huv,hua,hva⟩
  have hc := ZLattice.covolume_pos (Submodule.span ℤ (Set.range b)) MeasureTheory.volume
  have hd : ‖u‖ * ‖v‖ * ‖a‖ * K = 1 := by
    rw [hu,hv,ha]
    calc
      _ = R*S^2*K * t^3 := by ring
      _ = 1 := by rw [ht3, mul_inv_cancel₀ (by positivity)]
  rw [← sq_eq_sq₀ hc.le (by norm_num : (0:ℝ) ≤ 1), ← hm.volume,
    ← normalize_volume hr hs ha', huv, hua, hva, ← he, ← mul_pow, hd]

end

end GrossCrossings.Directional.WindowVoronoi
