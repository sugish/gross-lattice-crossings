import GrossCrossings.Directional.LensPairTransfer43
import GrossCrossings.Directional.LensRestore43
import GrossCrossings.Directional.LensStitch43

/-!
# Transfer with a north-free lower skeleton

Compactness permits one cap for the entire lower skeleton, including
the case in which it is empty. The cap is also applied to the given
contraction. Prepending the same deformation to every branch restores
the original starting map and fixes its entire south-pole locus.
-/

namespace GrossCrossings.Directional.LensPairTop44

open LensSphere31 LensNormalize39 LensProductDomain43 LensJoinDim41 LensCap39

section Caps
variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- One cap collapses a compact subset missing the north pole. -/
theorem cutoff {A : Set X} (hA : IsCompact A) {f : X → E n × ℝ}
    (hf : Continuous f) (hu : ∀ x, normSq (f x) = 1)
    (hl : ∀ x ∈ A, f x ≠ (0,1)) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ x ∈ A, cap a (f x) = (0,-1) := by
  let D : Set ℝ := insert 0 ((fun x => (f x).2) '' A)
  have hD : IsCompact D := (hA.image hf.snd).insert 0
  have hz : (0 : ℝ) ∈ D := Set.mem_insert _ _
  obtain ⟨u,huD,hmax⟩ := hD.exists_isGreatest ⟨0,hz⟩
  have hu0 : 0 ≤ u := hmax hz
  have hu1 : u < 1 := by
    rcases Set.mem_insert_iff.mp huD with rfl | ⟨x,hx,rfl⟩
    · exact zero_lt_one
    by_contra! h
    have hfx := hu x
    unfold normSq at hfx
    have ht : (f x).2 = 1 := by nlinarith [sq_nonneg ‖(f x).1‖]
    rw [ht] at hfx
    exact hl x hx (Prod.ext (norm_eq_zero.mp (by nlinarith)) ht)
  refine ⟨(u+1)/2,by linarith,by linarith,?_⟩
  intro x hx
  have hle : (f x).2 ≤ u := hmax (Set.mem_insert_iff.mpr (.inr ⟨x,hx,rfl⟩))
  exact LensCap39.south _ (by linarith)

/-- Join the normalized interpolation from the identity to a cap to
a prescribed branch starting at the cap. The branch endpoint is unchanged. -/
theorem prepend {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    {f : X → E n × ℝ} (hf : Continuous f) (hu : ∀ x, normSq (f x) = 1)
    {R : X × unitInterval → E n × ℝ} (hr : Continuous R) (hv : ∀ z, normSq (R z) = 1)
    (h0 : ∀ x, R (x,0) = cap a (f x))
    (hs : ∀ x, cap a (f x) = (0,-1) → ∀ t, R (x,t) = (0,-1)) :
    ∃ T : X × unitInterval → E n × ℝ, Continuous T ∧
      (∀ z, normSq (T z) = 1) ∧ (∀ x, T (x,0) = f x) ∧
      (∀ x, T (x,1) = R (x,1)) ∧
      (∀ x, f x = (0,-1) → ∀ t, T (x,t) = (0,-1)) ∧
      ∀ x y, f x = f y → (∀ t, R (x,t) = R (y,t)) → ∀ t, T (x,t) = T (y,t) := by
  obtain ⟨U,hU,huU,hU0,hU1,hUs,hUe⟩ :=
    LensRestore43.restore f (fun x => (f x).1) hf hf.fst hu (by intro x; simp) ha ha'
  have hj (x : X) : U (x,1) = R (x,0) := by
    rw [hU1,h0,Prod.mk.eta,normalize_of_unit (hu x)]
  let D (z : X × unitInterval) := R (z.1,1)
  obtain ⟨T,hT,hT0,hT1,ht⟩ := LensStitch43.stitch U R D hU hr
    (hr.comp (continuous_fst.prodMk continuous_const)) hj (fun _ => rfl)
  have slices (t : unitInterval) : ∃ s, (∀ x, T (x,t) = U (x,s)) ∨
      (∀ x, T (x,t) = R (x,s)) := by
    obtain ⟨s,h | h | h⟩ := ht t
    · exact ⟨s,.inl h⟩
    · exact ⟨s,.inr h⟩
    · exact ⟨1,.inr h⟩
  refine ⟨T,hT,?_,fun x => (hT0 x).trans (hU0 x),hT1,?_,?_⟩
  · rintro ⟨x,t⟩
    obtain ⟨s,h | h⟩ := slices t
    · rw [h,huU]
    · rw [h,hv]
  · intro x hx t
    obtain ⟨s,h | h⟩ := slices t
    · exact (h x).trans (hUs x hx s)
    · exact (h x).trans (hs x (by rw [hx]; exact LensCap39.south _ (by change -1 ≤ a; linarith)) s)
  · intro x y hxy he t
    obtain ⟨s,h | h⟩ := slices t
    · rw [h x,h y,hUe x y hxy (congrArg Prod.fst hxy)]
    · rw [h x,h y,he]

end Caps

variable {p N k n s : ℕ} [Fintype (C p)]

/-- It suffices for the initial map to miss the north pole below
the top layer. The branch deformations still start at that same map. -/
theorem transfer (hsk : s < k) (hd : k+3 < 4*n)
    (f : B p N k → E n × ℝ) (hf : Continuous f) (hu : ∀ x, normSq (f x) = 1)
    (hL : ∀ (a : C p) x, f (a • x) = f x) (hR : ∀ b x, f (right b x) = f x)
    (hl : ∀ x, dim x.val.1.val + dim x.val.2.val < k → f x ≠ (0,1))
    (H : B p N k × unitInterval → E n × ℝ)
    (hH : Continuous H) (hHu : ∀ z, normSq (H z) = 1)
    (hHR : ∀ b x t, H (right b x,t) = H (x,t))
    (hH0 : ∀ x, H (x,0) = f x) (hH1 : ∀ x, H (x,1) = (0,-1))
    (hHl : ∀ x, dim x.val.1.val + dim x.val.2.val ≤ s → ∀ t, H (x,t) = (0,-1)) :
    ∃ T : C p → B p N k × unitInterval → E n × ℝ,
      (∀ i, Continuous (T i)) ∧ (∀ i z, normSq (T i z) = 1) ∧
      (∀ i (a : C p) x t, T i (a • x,t) = T i (x,t)) ∧
      (∀ i b x t, T i (right b x,t) = T i (x,t)) ∧
      (∀ i x, T i (x,0) = f x) ∧
      (∀ i x, f x = (0,-1) → ∀ t, T i (x,t) = (0,-1)) ∧
      (∀ i j, i ≠ j → ∀ x, T i (x,1) = (0,-1) ∨ T j (x,1) = (0,-1)) ∧
      ∃ L : B p N k × unitInterval → E n × ℝ, Continuous L ∧
        (∀ z, normSq (L z) = 1) ∧
        (∀ (a : C p) x t, L (a • x,t) = L (x,t)) ∧
        (∀ b x t, L (right b x,t) = L (x,t)) ∧
        (∀ x, L (x,0) = (0,-1) + ∑ i, (T i (x,1) - (0,-1))) ∧
        (∀ x, L (x,1) = (0,-1)) ∧
        ∀ x, dim x.val.1.val + dim x.val.2.val ≤ s → ∀ t, L (x,t) = (0,-1) := by
  let A : Set (B p N k) := {x | dim x.val.1.val + dim x.val.2.val ≤ k-1}
  have hA : IsClosed A := LensJoinSublevel41.isClosed_add_dim_le
    (continuous_subtype_val.comp continuous_subtype_val.fst)
    (continuous_subtype_val.comp continuous_subtype_val.snd) (k-1)
  have hlow : ∀ x ∈ A, f x ≠ (0,1) := by
    intro x hx
    change dim x.val.1.val + dim x.val.2.val ≤ k-1 at hx
    exact hl x (by omega)
  obtain ⟨a,ha,ha',hc⟩ := cutoff hA.isCompact hf hu hlow
  have hneg : cap a ((0 : E n),-1) = (0,-1) :=
    LensCap39.south _ (by change -1 ≤ a; linarith)
  have htop (x : B p N k) (hx : dim x.val.1.val + dim x.val.2.val < k) :
      cap a (f x) = (0,-1) :=
    hc x (show dim x.val.1.val + dim x.val.2.val ≤ k-1 by omega)
  obtain ⟨R,hR',huR,hRl,hRr,hR0,hRs,hRd,L,hLc,hLu,hLl,hLr,hL0,hL1,hLs⟩ :=
    LensPairTransfer43.transfer hsk hd (fun x => cap a (f x)) ((continuous_cap n a).comp hf)
      (fun x => LensCap39.sphere ha ha' _ (hu x))
      (fun g x => congrArg (cap a) (hL g x)) (fun b x => congrArg (cap a) (hR b x)) htop
      (fun z => cap a (H z)) ((continuous_cap n a).comp hH)
      (fun z => LensCap39.sphere ha ha' _ (hHu z))
      (fun b x t => congrArg (cap a) (hHR b x t)) (fun x => congrArg (cap a) (hH0 x))
      (fun x => (congrArg (cap a) (hH1 x)).trans hneg)
      (fun x hx t => (congrArg (cap a) (hHl x hx t)).trans hneg)
  choose T hT huT hT0 hT1 hTs hTe using
    fun i => prepend ha ha' hf hu (hR' i) (huR i) (hR0 i) (hRs i)
  refine ⟨T,hT,huT,fun i g x => hTe i _ _ (hL g x) (hRl i g x),
    fun i b x => hTe i _ _ (hR b x) (hRr i b x),hT0,hTs,?_,
    L,hLc,hLu,hLl,hLr,?_,hL1,hLs⟩
  · intro i j hij x
    rw [hT1,hT1]
    exact hRd i j hij x
  · intro x
    simp only [hT1]
    exact hL0 x

#print axioms cutoff
#print axioms prepend
#print axioms transfer

end GrossCrossings.Directional.LensPairTop44
