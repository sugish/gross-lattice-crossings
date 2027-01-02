import GrossCrossings.Directional.LensRay46Avoid

/-! # Independent columns in every face of every projected join

Induct on the finite set of slots. The matrix is held fixed on the
old slots, so each new test reduces to a test on one fewer column.
-/

noncomputable section
namespace GrossCrossings.Directional.LensRay46Avoid

open LensSphere31

variable {p N n : ℕ}

def GoodOn (p : ℕ) (side : Bool) (v : Fin N → Fin n → ℂ) (D : Finset (Fin N)) : Prop :=
  ∀ (I : Finset (Fin n)) (S : Finset (Fin N)), S ⊆ D → S.card ≤ 2*I.card →
    ∀ (g : Fin N → C p) (a : Fin N → ℝ),
      (∑ i ∈ S, a i • project side I (g i) (v i)) = 0 → ∀ i ∈ S, a i = 0

theorem good_on [Fintype (C p)] (n : ℕ) (side : Bool) (D : Finset (Fin N)) :
    ∃ v : Fin N → Fin n → ℂ, GoodOn p side v D := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    exact ⟨0, fun _ _ hs _ _ _ _ i hi => (Finset.notMem_empty i (hs hi)).elim⟩
  | @insert k D hk ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨w,hw⟩ := fresh (p := p) side v k
    let u := Function.update v k w
    have old {i} (hi : i ∈ D) : u i = v i :=
      Function.update_of_ne (show i ≠ k from fun h => hk (h ▸ hi)) _ _
    refine ⟨u,?_⟩
    intro I S hS hs g a he
    by_cases h : k ∈ S
    · have hd : S.erase k ⊆ D := by
        intro i hi
        obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
        exact (Finset.mem_insert.mp (hS hi)).resolve_left hne
      have hc : (S.erase k).card < 2*I.card :=
        lt_of_lt_of_le (Finset.card_erase_lt_of_mem h) hs
      let t (i : Fin N) := a i • project side I (g i) (v i)
      have eq : (∑ i ∈ S.erase k, t i) + a k • project side I (g k) w = 0 := by
        rw [← Finset.sum_erase_add _ _ h] at he
        rw [show u k = w from Function.update_self _ _ _] at he
        refine Eq.trans (congrArg (· + a k • project side I (g k) w) ?_) he
        exact Finset.sum_congr rfl fun i hi => by rw [old (hd hi)]
      have hak : a k = 0 := by
        by_contra hne
        let P := hull side v I (S.erase k) g
        have hm : ∑ i ∈ S.erase k, t i ∈ P :=
          P.sum_mem (fun i hi => P.smul_mem (a i) (mem_hull _ _ _ _ _ hi))
        apply hw I (S.erase k) g hc
        apply (P.smul_mem_iff hne).mp
        rw [eq_neg_of_add_eq_zero_right eq]
        exact P.neg_mem hm
      rw [hak, zero_smul, add_zero] at eq
      intro i hi
      by_cases hki : i = k
      · exact hki ▸ hak
      exact hv I _ hd hc.le g a eq i (Finset.mem_erase.mpr ⟨hki,hi⟩)
    · have hd : S ⊆ D := by
        intro i hi
        exact (Finset.mem_insert.mp (hS hi)).resolve_left (fun e => h (e ▸ hi))
      apply hv I S hd hs g a
      refine Eq.trans ?_ he
      exact Finset.sum_congr rfl fun i hi => by rw [old (hd hi)]

#print axioms good_on

end GrossCrossings.Directional.LensRay46Avoid
