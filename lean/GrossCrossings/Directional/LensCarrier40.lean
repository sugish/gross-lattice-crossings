import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max

/-!
# Carriers for moving barycenters in a join of polygons

A vertex is a polygon index together with a vertex on that polygon.
The choice of an unused polygon depends only on the occupied indices.
At a move the smaller faces retain their barycenters, and the larger
faces have already moved to chosen vertices. A fixed vertex on each
polygon prevents collisions from violating the adjacency rule.
-/

namespace GrossCrossings.Directional.LensCarrier40

open Finset

variable {ι κ : Type*} {n : ℕ}

/-- Distinct vertices in the same polygon have to satisfy the given relation. -/
def Compatible (R : ι → κ → κ → Prop) (S : Finset (ι × κ)) : Prop :=
  ∀ i a b, (i, a) ∈ S → (i, b) ∈ S → a ≠ b → R i a b

theorem Compatible.mono {R : ι → κ → κ → Prop} {S T : Finset (ι × κ)}
    (h : Compatible R T) (hsub : S ⊆ T) : Compatible R S :=
  fun i a b ha hb => h i a b (hsub ha) (hsub hb)

def Unused (S : Finset (ι × κ)) (i : ι) : Prop := ∀ a, (i, a) ∉ S

/-- The selector is global, so subchains use the same choice at a common face. -/
theorem exists_pick [DecidableEq ι] [Fintype ι] [Nonempty ι] :
    ∃ pick : Finset (ι × κ) → ι,
      (∀ S, S.card < Fintype.card ι → Unused S (pick S)) ∧
      ∀ S T, S.image Prod.fst = T.image Prod.fst → pick S = pick T := by
  have hex (J : Finset ι) : ∃ i : ι, J.card < Fintype.card ι → i ∉ J := by
    by_cases h : J.card < Fintype.card ι
    · obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card
        (show J.card < (univ : Finset ι).card by simpa using h)
      exact ⟨i, fun _ => hi⟩
    · exact ⟨Classical.arbitrary ι, fun hc => (h hc).elim⟩
  choose f hf using hex
  refine ⟨fun S => f (S.image Prod.fst), ?_, fun _ _ h => congrArg f h⟩
  intro S hs a ha
  exact hf (S.image Prod.fst) (card_image_le.trans_lt hs) (mem_image.mpr ⟨_, ha, rfl⟩)

variable {F : Fin (n + 1) → Finset (ι × κ)}

private theorem ranks (hF : StrictMono F) : StrictMono fun k => (F k).card :=
  fun _ _ h => card_lt_card (hF h)

/-- Distinct ranks from the current face through the largest face fit
in the indicated interval of integers. -/
theorem tail_card (hF : StrictMono F) (j : Fin (n + 1)) :
    (F j).card + (Ici j).card ≤ (F (Fin.last n)).card + 1 := by
  let c := fun k => (F k).card
  have hc : StrictMono c := ranks hF
  have hsub : (Ici j).image c ⊆ Icc (c j) (c (Fin.last n)) := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
    exact mem_Icc.mpr ⟨hc.monotone (mem_Ici.mp hk), hc.monotone (Fin.le_last k)⟩
  have he := card_le_card hsub
  rw [card_image_of_injective _ hc.injective, Nat.card_Icc] at he
  have hl := hc.monotone (Fin.le_last j)
  change c j + (Ici j).card ≤ c (Fin.last n) + 1
  omega

variable [DecidableEq ι] [DecidableEq κ]

def target (u : ι → κ) (pick : Finset (ι × κ) → ι) (S : Finset (ι × κ)) : ι × κ :=
  (pick S, u (pick S))

/-- Support while the barycenter of the face at position `j` is in transit. -/
def stage (F : Fin (n + 1) → Finset (ι × κ)) (u : ι → κ)
    (pick : Finset (ι × κ) → ι) (j : Fin (n + 1)) : Finset (ι × κ) :=
  F j ∪ (Ici j).image (fun k => target u pick (F k))

/-- Final cone after every barycenter has reached its chosen vertex. -/
def terminal (F : Fin (n + 1) → Finset (ι × κ)) (u : ι → κ)
    (pick : Finset (ι × κ) → ι) (v : ι) : Finset (ι × κ) :=
  insert (v, u v) (univ.image (fun k => target u pick (F k)))

variable {R : ι → κ → κ → Prop} (u : ι → κ) (pick : Finset (ι × κ) → ι)

theorem stage_card (hF : StrictMono F) (j : Fin (n + 1)) :
    (stage F u pick j).card ≤ (F (Fin.last n)).card + 1 :=
  (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans (tail_card hF j))

theorem stage_compatible (hF : StrictMono F) (hc : Compatible R (F (Fin.last n)))
    (hpick : ∀ k, Unused (F k) (pick (F k))) (j : Fin (n + 1)) :
    Compatible R (stage F u pick j) := by
  have hstate (i : ι) (a : κ) (ha : (i, a) ∈ stage F u pick j) :
      (i, a) ∈ F j ∨ (a = u i ∧ Unused (F j) i) := by
    rcases mem_union.mp ha with hm | hm
    · exact Or.inl hm
    obtain ⟨k, hk, he⟩ := mem_image.mp hm
    obtain ⟨hi, hv⟩ := Prod.mk.inj he
    subst i
    exact Or.inr ⟨hv.symm, fun z hz => hpick k z (hF.monotone (mem_Ici.mp hk) hz)⟩
  intro i a b ha hb hab
  rcases hstate i a ha with ha' | ⟨ha', hna⟩ <;>
    rcases hstate i b hb with hb' | ⟨hb', hnb⟩
  · exact (hc.mono (hF.monotone (Fin.le_last j))) i a b ha' hb' hab
  · exact (hnb a ha').elim
  · exact (hna b hb').elim
  · exact (hab (ha'.trans hb'.symm)).elim

theorem terminal_card (hF : StrictMono F) (h₀ : (F 0).Nonempty) (v : ι) :
    (terminal F u pick v).card ≤ (F (Fin.last n)).card + 1 := by
  refine (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le _).trans ?_)
  have h := tail_card hF 0
  have hpos := card_pos.mpr h₀
  rw [Fin.card_Ici, Fin.val_zero] at h
  rw [card_univ, Fintype.card_fin]
  omega

theorem terminal_compatible (R : ι → κ → κ → Prop) (v : ι) :
    Compatible R (terminal F u pick v) := by
  have hu (i : ι) (a : κ) (h : (i, a) ∈ terminal F u pick v) : a = u i := by
    rcases mem_insert.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl
    obtain ⟨k, -, he⟩ := mem_image.mp h
    obtain ⟨hi, hv⟩ := Prod.mk.inj he
    subst i
    exact hv.symm
  exact fun i a b ha hb hab => (hab ((hu i a ha).trans (hu i b hb).symm)).elim

/-- Integer cut for the global schedule. As `s` decreases, all faces of
size at least `s` have moved and the smaller faces retain their barycenters. -/
def cut (F : Fin (n + 1) → Finset (ι × κ)) (u : ι → κ)
    (pick : Finset (ι × κ) → ι) (s : ℕ) : Finset (ι × κ) :=
  univ.biUnion fun k => if (F k).card < s then F k else {target u pick (F k)}

theorem cut_initial (hF : StrictMono F) {s : ℕ} (hs : (F (Fin.last n)).card < s) :
    cut F u pick s = F (Fin.last n) := by
  ext z
  constructor
  · intro hz
    obtain ⟨k, -, hk⟩ := mem_biUnion.mp hz
    rw [if_pos (((ranks hF).monotone (Fin.le_last k)).trans_lt hs)] at hk
    exact hF.monotone (Fin.le_last k) hk
  · intro hz
    exact mem_biUnion.mpr ⟨Fin.last n, mem_univ _, by rwa [if_pos hs]⟩

theorem cut_final (F : Fin (n + 1) → Finset (ι × κ)) :
    cut F u pick 0 = univ.image (fun k => target u pick (F k)) := by
  ext z
  simp [cut, eq_comm]

/-- The two adjacent cuts are contained in a single carrier. This includes
steps at which the chain has no face of the specified size. -/
theorem cut_pair_subset (hF : StrictMono F) (s : ℕ) :
    ∃ j, cut F u pick (s + 1) ∪ cut F u pick s ⊆ stage F u pick j := by
  let J := univ.filter (fun k => (F k).card ≤ s)
  have hex : ∃ j, (∀ k, (F k).card ≤ s → k ≤ j) ∧
      (∀ k, s ≤ (F k).card → j ≤ k) := by
    by_cases h : J.Nonempty
    · refine ⟨J.max' h, fun k hk => le_max' J k (mem_filter.mpr ⟨mem_univ _, hk⟩), ?_⟩
      intro k hk
      have hj := (mem_filter.mp (J.max'_mem h)).2
      exact (ranks hF).le_iff_le.mp (hj.trans hk)
    · exact ⟨0, fun k hk => (h ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩).elim,
        fun k _ => Fin.zero_le k⟩
  obtain ⟨j, hlo, hhi⟩ := hex
  have hsub (t : ℕ) (ht : s ≤ t) (ht' : t ≤ s + 1) :
      cut F u pick t ⊆ stage F u pick j := by
    intro z hz
    obtain ⟨k, -, hk⟩ := mem_biUnion.mp hz
    apply mem_union.mpr
    by_cases h : (F k).card < t
    · rw [if_pos h] at hk
      exact Or.inl (hF.monotone (hlo k (by omega)) hk)
    · rw [if_neg h, mem_singleton] at hk
      exact Or.inr (mem_image.mpr ⟨k, mem_Ici.mpr (hhi k (by omega)), hk.symm⟩)
  exact ⟨j, union_subset (hsub _ (by omega) le_rfl) (hsub _ le_rfl (by omega))⟩

/-- Each interpolation is supported in the union of the two endpoint
carriers. Any subset, including the actual support, obeys the same bound. -/
theorem move (hF : StrictMono F) (hc : Compatible R (F (Fin.last n)))
    (hpick : ∀ k, Unused (F k) (pick (F k))) (s : ℕ) {S : Finset (ι × κ)}
    (hsub : S ⊆ cut F u pick (s + 1) ∪ cut F u pick s) :
    Compatible R S ∧ S.card ≤ (F (Fin.last n)).card + 1 := by
  obtain ⟨j, hj⟩ := cut_pair_subset u pick hF s
  exact ⟨(stage_compatible u pick hF hc hpick j).mono (hsub.trans hj),
    (card_le_card (hsub.trans hj)).trans (stage_card u pick hF j)⟩

/-- The last move contracts the fixed vertices to one further fixed vertex. -/
theorem finish (hF : StrictMono F) (h₀ : (F 0).Nonempty) (v : ι)
    {S : Finset (ι × κ)} (hsub : S ⊆ insert (v, u v) (cut F u pick 0)) :
    Compatible R S ∧ S.card ≤ (F (Fin.last n)).card + 1 := by
  rw [cut_final] at hsub
  exact ⟨(terminal_compatible (F := F) u pick R v).mono hsub,
    (card_le_card hsub).trans (terminal_card u pick hF h₀ v)⟩

/-- One selector works on every simplex of the barycentric subdivision
whose largest face uses fewer vertices than there are polygons. -/
theorem carriers [Fintype ι] [Nonempty ι] (R : ι → κ → κ → Prop) (u : ι → κ) :
    ∃ pick : Finset (ι × κ) → ι,
      (∀ S T, S.image Prod.fst = T.image Prod.fst → pick S = pick T) ∧
      ∀ (n : ℕ) (F : Fin (n + 1) → Finset (ι × κ)), StrictMono F →
        Compatible R (F (Fin.last n)) → (F (Fin.last n)).card < Fintype.card ι →
        (∀ k, Unused (F k) (pick (F k))) ∧
        (∀ s S, S ⊆ cut F u pick (s + 1) ∪ cut F u pick s →
          Compatible R S ∧ S.card ≤ (F (Fin.last n)).card + 1) ∧
        ((F 0).Nonempty → ∀ v S, S ⊆ insert (v, u v) (cut F u pick 0) →
          Compatible R S ∧ S.card ≤ (F (Fin.last n)).card + 1) := by
  obtain ⟨pick, hpick, he⟩ := exists_pick (ι := ι) (κ := κ)
  refine ⟨pick, he, ?_⟩
  intro n F hF hc hsmall
  have hfresh (k) : Unused (F k) (pick (F k)) :=
    hpick _ (((ranks hF).monotone (Fin.le_last k)).trans_lt hsmall)
  exact ⟨hfresh, fun s _ hs => move u pick hF hc hfresh s hs,
    fun h₀ v _ hs => finish u pick hF h₀ v hs⟩

#print axioms exists_pick
#print axioms stage_card
#print axioms stage_compatible
#print axioms cut_pair_subset
#print axioms carriers

end GrossCrossings.Directional.LensCarrier40
