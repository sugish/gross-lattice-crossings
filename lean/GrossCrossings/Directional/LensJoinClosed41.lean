import GrossCrossings.Directional.LensJoinModel41

/-!
# Closed and compact domains in the two-join model

Distinct labels cannot both be positive in one slot. This gives a closed
condition on the whole ambient array space. Normalization puts all valid
arrays in the compact unit cube.
-/

namespace GrossCrossings.Directional

open LensSphere31 LensWeightJoin41 LensJoinModel41

namespace LensJoinClosed41

theorem valid_perm {ι G : Type*} [Fintype ι] [Fintype G] {w v : ι → G → ℝ}
    (τ : Equiv.Perm G) (he : ∀ i g, v i (τ g) = w i g) (hw : Valid w) : Valid v where
  nonneg i g := by
    obtain ⟨j,rfl⟩ := τ.surjective g
    rw [he]
    exact hw.nonneg i j
  sum_one := (total_reindex (w := w) (v := v) (Equiv.refl ι) (fun _ => τ) he).trans hw.sum_one
  single i g h hg hh := by
    obtain ⟨j,rfl⟩ := τ.surjective g
    obtain ⟨k,rfl⟩ := τ.surjective h
    rw [he] at hg hh
    exact congrArg τ (hw.single i j k hg hh)

theorem isClosed_valid (ι G : Type*) [Fintype ι] [Fintype G] :
    IsClosed {w : ι → G → ℝ | Valid w} := by
  have hc (i : ι) (g : G) : Continuous (fun w : ι → G → ℝ => w i g) :=
    (continuous_apply g).comp (continuous_apply i)
  have he : {w : ι → G → ℝ | Valid w} =
      ((⋂ i, ⋂ g, {w | 0 ≤ w i g}) ∩ {w | total w = 1}) ∩
      ⋂ i, ⋂ g, ⋂ h, ⋂ (_ : g ≠ h), ({w | w i g ≤ 0} ∪ {w | w i h ≤ 0}) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union]
    constructor
    · intro hw
      refine ⟨⟨hw.nonneg, hw.sum_one⟩, ?_⟩
      intro i g h hne
      exact or_iff_not_imp_left.mpr fun hg =>
        le_of_not_gt fun hh => hne (hw.single i g h (lt_of_not_ge hg) hh)
    · rintro ⟨⟨hn,hs⟩,hu⟩
      refine ⟨hn,hs,?_⟩
      intro i g h hg hh
      by_contra hne
      exact (hu i g h hne).elim hg.not_ge hh.not_ge
  rw [he]
  exact ((isClosed_iInter fun i => isClosed_iInter fun g =>
    isClosed_le continuous_const (hc i g)).inter
      (isClosed_eq (continuous_total continuous_id) continuous_const)).inter
    (isClosed_iInter fun i => isClosed_iInter fun g => isClosed_iInter fun h =>
      isClosed_iInter fun _ => (isClosed_le (hc i g) continuous_const).union
        (isClosed_le (hc i h) continuous_const))

theorem isCompact_valid (ι G : Type*) [Fintype ι] [Fintype G] :
    IsCompact {w : ι → G → ℝ | Valid w} := by
  refine (isCompact_Icc (a := (0 : ι → G → ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_valid ι G) ?_
  intro w hw
  change Valid w at hw
  refine ⟨hw.nonneg, ?_⟩
  intro i g
  have h₁ : w i g ≤ ∑ k, w i k :=
    Finset.single_le_sum (f := w i) (fun k _ => hw.nonneg i k) (Finset.mem_univ g)
  have h₂ : (∑ k, w i k) ≤ ∑ j, ∑ k, w j k :=
    Finset.single_le_sum (f := fun j => ∑ k, w j k)
      (fun j _ => Finset.sum_nonneg fun k _ => hw.nonneg j k) (Finset.mem_univ i)
  exact (h₁.trans h₂).trans_eq hw.sum_one

theorem isClosed_good (p N : ℕ) [Fintype (C p)] : IsClosed {x : Pair p N | Good x} :=
  (isClosed_valid (Fin N) (C p)).prod (isClosed_valid (Fin N) (C p))

theorem isCompact_good (p N : ℕ) [Fintype (C p)] : IsCompact {x : Pair p N | Good x} :=
  (isCompact_valid (Fin N) (C p)).prod (isCompact_valid (Fin N) (C p))

theorem isClosed_ht_le (p N m : ℕ) [Fintype (C p)] :
    IsClosed {x : Pair p N | ht x ≤ m} :=
  LensJoinSublevel41.isClosed_add_dim_le continuous_fst continuous_snd m

theorem isClosed_lowSet (p N m : ℕ) [NeZero p] [Fintype (C p)] :
    IsClosed (lowSet p N m) :=
  (isClosed_good p N).inter (isClosed_ht_le p N m)

theorem isCompact_lowSet (p N m : ℕ) [NeZero p] [Fintype (C p)] :
    IsCompact (lowSet p N m) :=
  (isCompact_good p N).inter_right (isClosed_ht_le p N m)

#print axioms isClosed_good
#print axioms isClosed_ht_le
#print axioms isClosed_lowSet
#print axioms isCompact_good
#print axioms isCompact_lowSet

end LensJoinClosed41

namespace LensJoinModel41.MovesBy

variable {p N m : ℕ} [Fintype (C p)] {a b : C p} {x y : Pair p N}

theorem good (h : MovesBy a b x y) (hx : Good x) : Good y :=
  ⟨LensJoinClosed41.valid_perm (Equiv.mulLeft a) h.1 hx.1,
   LensJoinClosed41.valid_perm (Equiv.mulLeft b) h.2 hx.2⟩

theorem mem_lowSet [NeZero p] (h : MovesBy a b x y) (hx : x ∈ lowSet p N m) :
    y ∈ lowSet p N m :=
  ⟨h.good hx.1, h.ht_eq.trans_le hx.2⟩

#print axioms good
#print axioms mem_lowSet

end LensJoinModel41.MovesBy
end GrossCrossings.Directional
