import GrossCrossings.Directional.SignFiberCRT

/-!
# Representatives for a single vertical fiber

The normalization used for the global experiment can be at any coordinate,
including a free sign. We change representatives before splitting off the
free signs. This is the combinatorial step in §§2 and 4 of
`poisson-fiber-law.md`. The exceptional case with no visible coordinate
has its own count in `SignFiberCRT.normalized_card_of_invisible`.
-/

namespace GrossCrossings.Directional.SignFiberRepresentatives

open SignFiberCRT

variable {ι : Type*}

/-- One positive sign fixes the orientation of a full row. -/
abbrev Normal (i : ι) := {σ : ι → Bool // σ i = true}

def normalize (i : ι) (σ : ι → Bool) : Normal i :=
  if h : σ i = true then ⟨σ, h⟩ else ⟨SignFiberCRT.flip σ, by simp [SignFiberCRT.flip, h]⟩

theorem normalize_flip (i : ι) (σ : ι → Bool) :
    normalize i (SignFiberCRT.flip σ) = normalize i σ := by
  apply Subtype.ext
  cases h : σ i <;> simp [normalize, SignFiberCRT.flip, h]

theorem normalize_normal (i : ι) (σ : Normal i) : normalize i σ.val = σ := by
  simp [normalize, σ.property]

theorem normalize_twice (i j : ι) (σ : Normal i) :
    normalize i (normalize j σ.val).val = σ := by
  unfold normalize
  split
  · simp [σ.property]
  · exact (normalize_flip i σ.val).trans (normalize_normal i σ)

/-- Switching the pinned coordinate does not change the underlying sign class. -/
def repEquiv (i j : ι) : Normal i ≃ Normal j where
  toFun σ := normalize j σ.val
  invFun σ := normalize i σ.val
  left_inv := normalize_twice i j
  right_inv := normalize_twice j i

theorem test_normalize (test : (ι → Bool) → Prop) (ht : ∀ σ, test (SignFiberCRT.flip σ) ↔ test σ)
    (i : ι) (σ : ι → Bool) : test (normalize i σ).val ↔ test σ := by
  unfold normalize
  split
  · exact Iff.rfl
  · exact ht σ

variable [Fintype ι] [DecidableEq ι] {J : Finset ι}

/-- Assemble the visible signs and an arbitrary assignment of the free signs. -/
def combine (J : Finset ι) (σ : ↥Jᶜ → Bool) (τ : ↥J → Bool) : ι → Bool :=
  fun i => if h : i ∈ J then τ ⟨i,h⟩ else σ ⟨i,Finset.mem_compl.mpr h⟩

theorem combine_external (σ : ↥Jᶜ → Bool) (τ : ↥J → Bool) (i : ↥Jᶜ) :
    combine J σ τ i.val = σ i := by
  rw [combine, dif_neg (Finset.mem_compl.mp i.property)]

theorem combine_internal (σ : ↥Jᶜ → Bool) (τ : ↥J → Bool) (i : ↥J) :
    combine J σ τ i.val = τ i := by
  rw [combine, dif_pos i.property]

/-- External representatives times all internal signs, before changing the pin. -/
def join (J : Finset ι) (o : ↥Jᶜ) :
    (Normal o × (↥J → Bool)) ≃ Normal o.val where
  toFun p := ⟨combine J p.1.val p.2, (combine_external _ _ o).trans p.1.property⟩
  invFun σ := (⟨fun i => σ.val i.val, σ.property⟩, fun i => σ.val i.val)
  left_inv p := Prod.ext (Subtype.ext (funext (combine_external _ _)))
    (funext (combine_internal _ _))
  right_inv σ := by
    apply Subtype.ext
    funext i
    change combine J _ _ i = _
    unfold combine
    split <;> rfl

/-- The first coordinate i may itself lie in J. -/
def representatives (J : Finset ι) (o : ↥Jᶜ) (i : ι) :
    (Normal o × (↥J → Bool)) ≃ Normal i :=
  (join J o).trans (repEquiv o.val i)

theorem representatives_test (o : ↥Jᶜ) (i : ι) (p : Normal o × (↥J → Bool))
    (test : (ι → Bool) → Prop) (ht : ∀ σ, test (SignFiberCRT.flip σ) ↔ test σ) :
    test (representatives J o i p).val ↔ test (combine J p.1.val p.2) :=
  test_normalize test ht i _

section Fibers

variable {G : Type*} [AddCommGroup G]
variable {t : G} {b : ι → G}

omit [DecidableEq ι] in
theorem same_normalize (ht : (2 : ℕ) • t = 0) (i : ι) (σ τ : ι → Bool) :
    SameFiber t b (normalize i σ).val τ ↔ SameFiber t b σ τ := by
  unfold normalize
  split
  · exact Iff.rfl
  · change SameFiber t b (SignFiberCRT.flip σ) τ ↔ _
    rw [SameFiber, SameFiber, vertical_flip t ht, neg_inj, neg_eq_iff_eq_neg, or_comm]

omit [DecidableEq ι] in
theorem same_symm (t : G) (b : ι → G) (σ τ : ι → Bool) :
    SameFiber t b σ τ ↔ SameFiber t b τ σ := by
  unfold SameFiber
  rw [eq_comm (a := vertical t b σ) (b := vertical t b τ)]
  exact or_congr Iff.rfl (by rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero])

/-- A positive visible coordinate excludes the opposite orientation. -/
theorem combine_same_iff (ht : (2 : ℕ) • t = 0) (N : ι → ℕ)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) (hb : ∀ i, N i • b i = 0)
    (hJ : ∀ i, i ∈ J ↔ (2 : ℕ) • b i = 0) (o : ↥Jᶜ)
    (σ τ : Normal o) (x y : ↥J → Bool) :
    SameFiber t b (combine J σ.val x) (combine J τ.val y) ↔ σ = τ := by
  rw [sameFiber_iff t ht b N hc hb]
  have hvis (j : ↥Jᶜ) : (2 : ℕ) • b j.val ≠ 0 :=
    fun h => Finset.mem_compl.mp j.property ((hJ _).mpr h)
  constructor
  · rintro (h | h)
    · apply Subtype.ext
      funext j
      simpa only [combine_external] using h j.val (hvis j)
    · have h' := h o.val (hvis o)
      simp [combine_external, σ.property, τ.property] at h'
  · rintro rfl
    left
    intro i hi
    let j : ↥Jᶜ := ⟨i, Finset.mem_compl.mpr fun h => hi ((hJ i).mp h)⟩
    exact (combine_external σ.val x j).trans (combine_external σ.val y j).symm

/-- The projection to the external representative is the fiber quotient. -/
theorem representatives_same_iff (ht : (2 : ℕ) • t = 0) (N : ι → ℕ)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) (hb : ∀ i, N i • b i = 0)
    (hJ : ∀ i, i ∈ J ↔ (2 : ℕ) • b i = 0) (o : ↥Jᶜ) (i : ι)
    (p q : Normal o × (↥J → Bool)) :
    SameFiber t b (representatives J o i p).val (representatives J o i q).val ↔
      p.1 = q.1 := by
  change SameFiber t b (normalize i (combine J p.1.val p.2)).val
    (normalize i (combine J q.1.val q.2)).val ↔ _
  rw [same_normalize ht, same_symm, same_normalize ht, combine_same_iff ht N hc hb hJ o, eq_comm]

/-- Restrict the bijection to a single visible pattern and a successful test.
The reference row can have any internal signs. -/
noncomputable def successful (ht : (2 : ℕ) • t = 0) (N : ι → ℕ)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) (hb : ∀ i, N i • b i = 0)
    (hJ : ∀ i, i ∈ J ↔ (2 : ℕ) • b i = 0) (o : ↥Jᶜ) (i : ι)
    (σ : Normal o) (y : ↥J → Bool)
    (test : (ι → Bool) → Prop) (hT : ∀ τ, test (SignFiberCRT.flip τ) ↔ test τ) :
    {x : ↥J → Bool // test (combine J σ.val x)} ≃
      {τ : ι → Bool // τ i = true ∧ SameFiber t b τ (combine J σ.val y) ∧ test τ} := by
  let e := representatives J o i
  have h (p : Normal o × (↥J → Bool)) :
      (SameFiber t b (e p).val (combine J σ.val y) ∧ test (e p).val) ↔
        p.1 = σ ∧ test (combine J p.1.val p.2) := by
    refine and_congr ?_ (representatives_test o i p test hT)
    change SameFiber t b (normalize i (combine J p.1.val p.2)).val _ ↔ _
    rw [same_normalize ht, combine_same_iff ht N hc hb hJ o]
  let F : {x : ↥J → Bool // test (combine J σ.val x)} →
      {τ : ι → Bool // τ i = true ∧ SameFiber t b τ (combine J σ.val y) ∧ test τ} :=
    fun x => ⟨(e (σ, x.val)).val, (e (σ, x.val)).property,
      (h (σ, x.val)).mpr ⟨rfl, x.property⟩⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro x z hxz
    have hh := congrArg Subtype.val hxz
    have he : e (σ, x.val) = e (σ, z.val) := Subtype.ext hh
    exact Subtype.ext (congrArg Prod.snd (e.injective he))
  · rintro ⟨τ, hi, hf, hv⟩
    obtain ⟨⟨p, x⟩, hpx⟩ := e.surjective ⟨τ, hi⟩
    have he : (e (p, x)).val = τ := congrArg Subtype.val hpx
    have hh := (h (p, x)).mp (by rw [he]; exact ⟨hf, hv⟩)
    change p = σ ∧ test (combine J p.val x) at hh
    obtain ⟨rfl, hx⟩ := hh
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩

theorem successful_card (ht : (2 : ℕ) • t = 0) (N : ι → ℕ)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) (hb : ∀ i, N i • b i = 0)
    (hJ : ∀ i, i ∈ J ↔ (2 : ℕ) • b i = 0) (o : ↥Jᶜ) (i : ι)
    (σ : Normal o) (y : ↥J → Bool)
    (test : (ι → Bool) → Prop) (hT : ∀ τ, test (SignFiberCRT.flip τ) ↔ test τ) :
    Nat.card {τ : ι → Bool // τ i = true ∧ SameFiber t b τ (combine J σ.val y) ∧ test τ} =
    Nat.card {x : ↥J → Bool // test (combine J σ.val x)} :=
  Nat.card_congr (successful ht N hc hb hJ o i σ y test hT).symm

/-- Use any explicit enumeration of the successful internal assignments. -/
theorem successful_finset (ht : (2 : ℕ) • t = 0) (N : ι → ℕ)
    (hc : Pairwise (fun i j => (N i).Coprime (N j))) (hb : ∀ i, N i • b i = 0)
    (hJ : ∀ i, i ∈ J ↔ (2 : ℕ) • b i = 0) (o : ↥Jᶜ) (i : ι)
    (σ : Normal o) (y : ↥J → Bool)
    (test : (ι → Bool) → Prop) (hT : ∀ τ, test (SignFiberCRT.flip τ) ↔ test τ)
    (S : Finset (↥J → Bool)) (hS : ∀ x, x ∈ S ↔ test (combine J σ.val x)) :
    Nat.card {τ : ι → Bool // τ i = true ∧ SameFiber t b τ (combine J σ.val y) ∧ test τ} =
      S.card := by
  classical
  rw [successful_card ht N hc hb hJ o i σ y test hT, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  congr 1
  ext x
  simpa using (hS x).symm

end Fibers

end GrossCrossings.Directional.SignFiberRepresentatives
