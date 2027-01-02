import GrossCrossings.Directional.LensRay46Labels

/-! # Simultaneous general position on a finite cyclic join

For each tested set I of coordinates, there are no zeros below real
dimension 2|I|. On any face of that dimension there is at most one
zero in the relative interior. To see this, cancel one column in the
two barycentric relations and apply independence to the remaining
columns. The normalization of each relation then fixes the scale.
-/

noncomputable section
namespace GrossCrossings.Directional

open LensSphere31 LensJoinAction41 LensJoinDim41 LensFactor45

variable {p N n : ℕ} [Fintype (C p)]

namespace LensRay46Avoid

variable {side : Bool} {v : Fin N → Fin n → ℂ} {I : Finset (Fin n)} {x y : J p N}

/-- No coordinate selection can vanish below the expected dimension. -/
theorem bound (hv : GoodOn p side v Finset.univ) (h : ∀ i ∈ I, test side v x i = 0) :
    2*I.card ≤ dim x.val := by
  by_contra! hn
  have hs : (active x.val).card ≤ 2*I.card := by
    rw [← dim_add_one x.property]
    exact hn
  obtain ⟨j,hj⟩ := active_nonempty x.property
  have he := hv I _ (Finset.subset_univ _) hs (label x) (mass x) (zero_sum h) j hj
  exact (mem_active.mp hj).ne' he

/-- There is at most one zero with a given active set and labels in
dimension at most 2|I|. This also covers I empty, i.e. vertices. -/
theorem face_unique (hv : GoodOn p side v Finset.univ)
    (hd : dim x.val ≤ 2*I.card)
    (hx : ∀ i ∈ I, test side v x i = 0) (hy : ∀ i ∈ I, test side v y i = 0)
    (hs : active x.val = active y.val) (hl : label x = label y) : x = y := by
  let S := active x.val
  let V (j : Fin N) := project side I (label x j) (v j)
  have h₁ : ∑ j ∈ S, mass x j • V j = 0 := zero_sum hx
  have h₂ : ∑ j ∈ S, mass y j • V j = 0 := by
    simp only [S,V,hs,hl]
    exact zero_sum hy
  obtain ⟨k,hk⟩ := active_nonempty x.property
  let a (i : Fin N) := mass y k * mass x i - mass x k * mass y i
  have ha : a k = 0 := sub_eq_zero.mpr (mul_comm _ _)
  have he : ∑ j ∈ S, a j • V j = 0 := by
    simp only [a,sub_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum,h₁,h₂,
      smul_zero,sub_zero]
  have hc : (S.erase k).card ≤ 2*I.card := by
    rw [Finset.card_erase_of_mem hk]
    exact hd
  have h₀ : ∑ j ∈ S.erase k, a j • V j = 0 := by
    rw [← Finset.sum_erase_add S _ hk,ha,zero_smul,add_zero] at he
    exact he
  have hall (i : Fin N) : a i = 0 := by
    by_cases hi : i ∈ S
    · by_cases heq : i = k
      · exact heq ▸ ha
      exact hv I _ (Finset.subset_univ _) hc (label x) a h₀ i
        (Finset.mem_erase.mpr ⟨heq,hi⟩)
    · have hi' : i ∉ active y.val := hs ▸ hi
      unfold a
      rw [mass_off x hi,mass_off y hi',mul_zero,mul_zero,sub_zero]
  have hk' : mass y k = mass x k := by
    have he₀ : ∑ j ∈ S, a j = 0 := Finset.sum_eq_zero fun j _ => hall j
    have hm : ∑ j ∈ S, mass y j = 1 := by
      rw [show S = active y.val from hs]
      exact mass_total y
    simp only [a,Finset.sum_sub_distrib,← Finset.mul_sum,hm,
      show ∑ j ∈ S, mass x j = 1 from mass_total x,mul_one] at he₀
    exact sub_eq_zero.mp he₀
  apply ext_label hl
  intro i
  have eq : mass y k * mass x i = mass x k * mass y i := sub_eq_zero.mp (hall i)
  rw [hk'] at eq
  exact mul_left_cancel₀ (mem_active.mp hk).ne' eq

theorem finite (hv : GoodOn p side v Finset.univ) (I : Finset (Fin n)) :
    {x : J p N | dim x.val ≤ 2*I.card ∧ ∀ i ∈ I, test side v x i = 0}.Finite := by
  let code (z : J p N) := (active z.val, label z)
  refine Set.Finite.of_injOn (f := code) (t := Set.univ) (fun _ _ => Set.mem_univ _)
    ?_ (Set.finite_univ)
  intro x hx y hy h
  exact face_unique hv hx.1 hx.2 hy.2 (congrArg Prod.fst h) (congrArg Prod.snd h)

end LensRay46Avoid

namespace LensPrimary46

open LensRay46Avoid

/-- A single choice of columns realises all finitely many tests. -/
theorem generic (p N n : ℕ) [Fintype (C p)] (side : Bool) :
    Nonempty (ListData p N n side) := by
  obtain ⟨v,hv⟩ := good_on (p := p) n side (Finset.univ : Finset (Fin N))
  exact ⟨test side v,test_cont side v,test_act side v,fun _ _ h => bound hv h,
    LensRay46Avoid.finite hv⟩

#print axioms generic

end LensPrimary46
end GrossCrossings.Directional
