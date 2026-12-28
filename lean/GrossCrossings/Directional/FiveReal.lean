import GrossCrossings.Directional.FiveLattice

/-!
# Real interpretation of the finite incidence calculation

The signed short vectors of a full-rank lattice are represented by the
configuration in `lattice`. Its representatives are distinct real lines.
The real planes they span are in one-to-one correspondence with the
deduplicated lists used in `planeExcess`.
-/

namespace GrossCrossings.Directional.Five

open Module WindowIntegral

noncomputable section

variable {L : Submodule ℤ (Space 3)} [DiscreteTopology L] [IsZLattice ℝ L]

theorem independent_iff (B : Basis (Fin 3) ℤ L) (hvol : ZLattice.covolume L = 1)
    (x y z : L) :
    LinearIndependent ℝ ![(x : Space 3), (y : Space 3), (z : Space 3)] ↔
      det (coord B x) (coord B y) (coord B z) ≠ 0 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let u : Fin 3 → L := ![x,y,z]
  let w := fun i => (u i : Space 3)
  have heq : |e.toBasis.det w| = |(B.det u : ℝ)| := by
    rw [volume_eq e B w (fun i => (u i).property), hvol, one_mul]
  have hw : ![(x : Space 3), (y : Space 3), (z : Space 3)] = w := by
    funext i
    fin_cases i <;> rfl
  rw [hw, coord_det]
  change LinearIndependent ℝ w ↔ B.det u ≠ 0
  constructor
  · intro hi hz
    have hzero : e.toBasis.det w ≠ 0 := (e.toBasis.is_basis_iff_det.mp
      ⟨hi, hi.span_eq_top_of_card_eq_finrank' finrank_euclideanSpace.symm⟩).ne_zero
    simp [hzero,hz] at heq
  · intro h
    have hne : e.toBasis.det w ≠ 0 := by
      intro hz
      simp [hz] at heq
      exact h (by exact_mod_cast abs_eq_zero.mp heq.symm)
    exact (e.toBasis.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hne)).1

variable {s : List Vec} {x y z : Vec} {r : Vec → Space 3}

/-- All triples, including the dependent ones, are tested. -/
def Realizes (s : List Vec) (r : Vec → Space 3) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, LinearIndependent ℝ ![r x, r y, r z] ↔ det x y z ≠ 0

theorem realize (B : Basis (Fin 3) ℤ L) (hvol : ZLattice.covolume L = 1) {b : ℝ}
    (he : ∀ v, v ∈ s ↔ shortPos B b v) :
    ∃ f : Vec → L, (∀ v ∈ s, coord B (f v) = v ∧ ‖(f v : Space 3)‖ ≤ b) ∧
      Realizes s (fun v => f v) := by
  have h : ∀ v ∈ s, ∃ x : L, ‖(x : Space 3)‖ ≤ b ∧ coord B x = v :=
    fun v hv => ((he v).mp hv).2
  choose! f hf hf' using h
  refine ⟨f, fun v hv => ⟨hf' v hv, hf v hv⟩, ?_⟩
  intro x hx y hy z hz
  simpa only [hf' _ hx,hf' _ hy,hf' _ hz] using independent_iff B hvol (f x) (f y) (f z)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem extends_pair :
    ∀ s ∈ configs, ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      (∃ z ∈ s, det z x y ≠ 0) ∧ plane s [x,y] ∈ planes s := by
  decide +kernel

theorem pair_independent (hs : s ∈ configs) (hr : Realizes s r)
    (hx : x ∈ s) (hy : y ∈ s) (h : x ≠ y) :
    LinearIndependent ℝ ![r x, r y] := by
  obtain ⟨z,hz,hd⟩ := (extends_pair s hs x hx y hy h).1
  have hi := (hr z hz x hx y hy).mpr hd
  exact (linearIndependent_finCons.mp hi).1

theorem distinct_lines (hs : s ∈ configs) (hr : Realizes s r)
    (hx : x ∈ s) (hy : y ∈ s) (h : x ≠ y) :
    r x ∉ Submodule.span ℝ {r y} := by
  obtain ⟨_,ha⟩ := linearIndependent_fin2.mp (pair_independent hs hr hx hy h)
  rintro hm
  obtain ⟨a,he⟩ := Submodule.mem_span_singleton.mp hm
  exact ha a he

def flat (r : Vec → Space 3) (x y : Vec) :=
  Submodule.span ℝ {r x,r y}

theorem mem_flat (hs : s ∈ configs) (hr : Realizes s r)
    (hx : x ∈ s) (hy : y ∈ s) (h : x ≠ y) (hz : z ∈ s) :
    r z ∈ flat r x y ↔ det x y z = 0 := by
  have he : Set.range ![r x,r y] = {r x,r y} := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | hv)
      · exact ⟨0,rfl⟩
      · exact ⟨1,(Set.mem_singleton_iff.mp hv).symm⟩
  have hi : LinearIndependent ℝ ![r z,r x,r y] ↔
      LinearIndependent ℝ ![r x,r y] ∧ r z ∉ Submodule.span ℝ (Set.range ![r x,r y]) :=
    linearIndependent_finCons
  have hd : det z x y = det x y z := by unfold det; ring
  rw [he, hr z hz x hx y hy, hd, and_iff_right (pair_independent hs hr hx hy h)] at hi
  exact not_iff_not.mp hi.symm

theorem mem_plane (hs : s ∈ configs) (hr : Realizes s r)
    (hx : x ∈ s) (hy : y ∈ s) (h : x ≠ y) :
    z ∈ plane s [x,y] ↔ z ∈ s ∧ r z ∈ flat r x y := by
  simp only [plane, List.mem_filter, beq_iff_eq]
  exact and_congr_right fun hz => (mem_flat hs hr hx hy h hz).symm

def spanned (s : List Vec) (r : Vec → Space 3) : Set (Submodule ℝ (Space 3)) :=
  {P | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ flat r x y = P}

open scoped Classical in
def onPlane (s : List Vec) (r : Vec → Space 3) (P : Submodule ℝ (Space 3)) : List Vec :=
  s.filter (fun z => decide (r z ∈ P))

theorem mem_onPlane {P : Submodule ℝ (Space 3)} :
    z ∈ onPlane s r P ↔ z ∈ s ∧ r z ∈ P := by
  simp only [onPlane, List.mem_filter, decide_eq_true_eq]

theorem record_flat (hs : s ∈ configs) (hr : Realizes s r)
    (hx : x ∈ s) (hy : y ∈ s) (h : x ≠ y) :
    onPlane s r (flat r x y) = plane s [x,y] := by
  apply List.filter_congr
  intro z hz
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq, beq_iff_eq, mem_flat hs hr hx hy h hz])

theorem flat_le {P : Submodule ℝ (Space 3)}
    (hx : x ∈ s) (hy : y ∈ s)
    (he : onPlane s r (flat r x y) = onPlane s r P) : flat r x y ≤ P := by
  apply Submodule.span_le.mpr
  intro v hv
  have h₁ : x ∈ onPlane s r (flat r x y) :=
    mem_onPlane.mpr ⟨hx, Submodule.subset_span (by simp)⟩
  have h₂ : y ∈ onPlane s r (flat r x y) :=
    mem_onPlane.mpr ⟨hy, Submodule.subset_span (by simp)⟩
  rw [he] at h₁ h₂
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl
  · exact (mem_onPlane.mp h₁).2
  · exact (mem_onPlane.mp h₂).2

/-- Each real plane spanned by the recorded lines occurs exactly once. -/
theorem planes_bijective (hs : s ∈ configs) (hr : Realizes s r) :
    Set.BijOn (onPlane s r) (spanned s r) {t | t ∈ planes s} := by
  constructor
  · rintro P ⟨x,hx,y,hy,h,rfl⟩
    rw [record_flat hs hr hx hy h]
    exact (extends_pair s hs x hx y hy h).2
  constructor
  · rintro P ⟨x,hx,y,hy,_,rfl⟩ Q ⟨u,hu,v,hv,_,rfl⟩ he
    exact le_antisymm (flat_le hx hy he) (flat_le hu hv he.symm)
  · intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp ht)
    obtain ⟨hp,hlen⟩ := List.mem_sublistsLen.mp hp
    obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp hlen
    have hx : x ∈ s := hp.subset (by simp)
    have hy : y ∈ s := hp.subset (by simp)
    have h : x ≠ y := List.pairwise_iff_forall_sublist.mp (classified.2.1 s hs).1 hp
    exact ⟨_, ⟨x,hx,y,hy,h,rfl⟩, record_flat hs hr hx hy h⟩

def shortLines (L : Submodule ℤ (Space 3)) (b : ℝ) : Set (Submodule ℝ (Space 3)) :=
  {P | ∃ x : L, x ≠ 0 ∧ ‖(x : Space 3)‖ ≤ b ∧ Submodule.span ℝ {(x : Space 3)} = P}

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- The line count includes every real direction of a short lattice vector.
The representative is a positive vector in the chosen lattice coordinates. -/
theorem lines_bijective (B : Basis (Fin 3) ℤ L) {b : ℝ}
    (hs : s ∈ configs) (he : ∀ v, v ∈ s ↔ shortPos B b v)
    (f : Vec → L) (hf : ∀ v ∈ s, coord B (f v) = v ∧ ‖(f v : Space 3)‖ ≤ b)
    (hr : Realizes s (fun v => f v)) :
    Set.BijOn (fun v => Submodule.span ℝ {(f v : Space 3)}) {v | v ∈ s} (shortLines L b) := by
  constructor
  · intro v hv
    have hm : coord B (f v) ∈ signed s := by
      rw [(hf v hv).1]
      exact List.mem_append_left _ hv
    exact ⟨f v, ((signed_iff B he (f v)).mp hm).1, (hf v hv).2, rfl⟩
  constructor
  · intro v hv w hw h
    by_contra hne
    apply distinct_lines hs hr hv hw hne
    dsimp only at h
    rw [← h]
    exact Submodule.subset_span (by simp)
  · rintro P ⟨x,hx,hb,rfl⟩
    have hm := (signed_iff B he x).mpr ⟨hx,hb⟩
    rcases List.mem_append.mp hm with h | h
    · have heq := coord_injective B (hf _ h).1
      exact ⟨_,h,by simp only [heq]⟩
    · obtain ⟨v,hv,heq⟩ := List.mem_map.mp h
      have hn : f v = -x := by
        apply coord_injective B
        rw [(hf v hv).1,coord_neg,← heq]
        simp [opp]
      refine ⟨v,hv,?_⟩
      simp only [hn, Submodule.coe_neg]
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rw [Set.singleton_subset_iff]
        exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
      · apply Submodule.span_le.mpr
        rw [Set.singleton_subset_iff]
        have hx' : -(x : Space 3) ∈ Submodule.span ℝ {-(x : Space 3)} :=
          Submodule.subset_span (by simp)
        simpa using Submodule.neg_mem _ hx'

theorem full_iff_triple :
    ∀ s ∈ configs, ∀ t ∈ s.sublists,
      full t = true ↔ ∃ x ∈ t, ∃ y ∈ t, ∃ z ∈ t, det x y z ≠ 0 := by
  decide +kernel

/-- Full-rank subsets are selected without ordering or orientation assumptions. -/
theorem fullSets_iff (hs : s ∈ configs) (hr : Realizes s r) {t : List Vec} :
    t ∈ fullSets s ↔ t.Sublist s ∧
      ∃ x ∈ t, ∃ y ∈ t, ∃ z ∈ t, LinearIndependent ℝ ![r x,r y,r z] := by
  simp only [fullSets,List.mem_filter,List.mem_sublists]
  apply and_congr_right
  intro ht
  rw [full_iff_triple s hs t (List.mem_sublists.mpr ht)]
  constructor
  · rintro ⟨x,hx,y,hy,z,hz,hd⟩
    exact ⟨x,hx,y,hy,z,hz,(hr x (ht.subset hx) y (ht.subset hy) z (ht.subset hz)).mpr hd⟩
  · rintro ⟨x,hx,y,hy,z,hz,hi⟩
    exact ⟨x,hx,y,hy,z,hz,(hr x (ht.subset hx) y (ht.subset hy) z (ht.subset hz)).mp hi⟩

end

end GrossCrossings.Directional.Five
