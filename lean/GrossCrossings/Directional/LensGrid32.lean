import Mathlib.Data.Fintype.Lattice
import GrossCrossings.Directional.LensGridBoundary32

/-!
# Controlled chains on a finite rectangular grid

Build all cells of one total degree simultaneously. For a requested mesh,
choose a common positive input mesh for the finitely many filling problems.
A previously constructed rectangle up through the preceding degree at this
finer scale supplies compatible boundary chains. Only these boundary chains
are filled, with no changes to the lower layers.
-/

namespace GrossCrossings.Directional.LensGrid32

variable {X : Type*} {m n : ℕ}

/-- The previous cell and the translates required by the cyclic boundary operator.
At even steps all iterates are allowed, independently of the coefficient modulus. -/
def Step (g : X → X) (k : ℕ) (S T : Set X) : Prop :=
  S ⊆ T ∧ Set.MapsTo g S T ∧ (k % 2 = 0 → ∀ r : ℕ, Set.MapsTo (g^[r]) S T)

/-- Select a common positive lower bound without assuming monotonicity of
the filling radii. The original cellwise witnesses remain available. -/
private theorem uniform_radius (P : ℕ → ℕ → ℝ → Prop)
    (hf : ∀ i j, i ≤ m → j ≤ n → 0 < i + j → ∃ r : ℝ, 0 < r ∧ P i j r)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      ∀ i j, i ≤ m → j ≤ n → 0 < i + j → ∃ r : ℝ, δ ≤ r ∧ P i j r := by
  classical
  have h (w : Fin (m + 1) × Fin (n + 1)) :
      ∃ r : ℝ, 0 < r ∧ (0 < w.1.val + w.2.val → P w.1 w.2 r) := by
    by_cases hw : 0 < w.1.val + w.2.val
    · obtain ⟨r, hr, hP⟩ := hf w.1 w.2 (Nat.le_of_lt_succ w.1.isLt)
        (Nat.le_of_lt_succ w.2.isLt) hw
      exact ⟨r, hr, fun _ => hP⟩
    · exact ⟨ε, he, fun hp => (hw hp).elim⟩
  choose ρ hρ hP using h
  obtain ⟨w, hw⟩ := Finite.exists_min ρ
  refine ⟨min ε (ρ w), lt_min he (hρ w), min_le_left _ _, ?_⟩
  intro i j hi hj hij
  let v : Fin (m + 1) × Fin (n + 1) := (⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩)
  exact ⟨ρ v, (min_le_right _ _).trans (hw v), hP v hij⟩

open LensChain32

variable [MetricSpace X] {g h : X → X} {D : ℕ → ℕ → Set X} {x0 : X}

/-- A cell admits uniformly controlled fillings for all its small cycles. -/
def Fills (p : ℕ) [NeZero p] (S : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ (t : ℕ) (A : Ch p X),
    Held S r t A → bd A = 0 → ∃ F : Ch p X, Held S ε (t + 1) F ∧ bd F = A

variable {p : ℕ} [NeZero p]

private theorem uniform_filling
    (hf : ∀ i j, i ≤ m → j ≤ n → 0 < i + j → Fills p (D i j))
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ i j, i ≤ m → j ≤ n → 0 < i + j →
      ∀ (t : ℕ) (A : Ch p X), Held (D i j) δ t A → bd A = 0 →
        ∃ F : Ch p X, Held (D i j) ε (t + 1) F ∧ bd F = A := by
  obtain ⟨δ, hδ, hδε, hρ⟩ := uniform_radius (m := m) (n := n)
    (fun i j r => ∀ (t : ℕ) (A : Ch p X), Held (D i j) r t A → bd A = 0 →
      ∃ F : Ch p X, Held (D i j) ε (t + 1) F ∧ bd F = A)
    (fun i j hi hj hij => hf i j hi hj hij ε he) he
  refine ⟨δ, hδ, hδε, ?_⟩
  intro i j hi hj hij t A hA hz
  obtain ⟨r, hr, h⟩ := hρ i j hi hj hij
  exact h t A (hA.mono (Set.Subset.refl _) hr) hz

private theorem held_zero {S : Set X} {ε : ℝ} {t : ℕ} :
    Held S ε t (0 : Ch p X) := by
  intro _ _
  rfl

private theorem held_smul {S : Set X} {ε : ℝ} {t : ℕ} {A : Ch p X}
    (c : ZMod p) (hA : Held S ε t A) : Held S ε t (c • A) := by
  intro u hu
  simp [hA u hu]

open LensGridBoundary32

/-- The translate conditions in one direction guarantee support in the new cell. -/
theorem held_T {S D : Set X} {ε : ℝ} {t i : ℕ} {A : Ch p X}
    (hg : Isometry g) (hs : Step g i S D) (hA : Held S ε t A) :
    Held D ε t (T g i A) := by
  have h₀ := hA.mono hs.1 le_rfl
  have h₁ := hA.push g hg hs.2.1
  unfold T
  split
  · exact held_zero
  split
  · exact h₁.sub h₀
  · have hiter (r : ℕ) : Isometry (g^[r]) := by
      induction r with
      | zero => exact isometry_id
      | succ r ih =>
        rw [Function.iterate_succ]
        exact ih.comp hg
    have heven : i % 2 = 0 := by omega
    have hsum (m : ℕ) : Held D ε t (∑ r ∈ Finset.range m, push (g^[r]) A) := by
      induction m with
      | zero =>
        rw [Finset.sum_range_zero]
        exact held_zero
      | succ r ih =>
        rw [Finset.sum_range_succ]
        exact ih.add (hA.push _ (hiter r) (hs.2.2 heven r))
    exact hsum p

omit [MetricSpace X] in
private theorem B_agree {A A' : ℕ → ℕ → Ch p X} {i j k : ℕ}
    (he : ∀ a b, a + b ≤ k → A' a b = A a b) (hij : i + j ≤ k + 1) :
    B g h A' i j = B g h A i j := by
  unfold B
  have hg : T g i (A' (i - 1) j) = T g i (A (i - 1) j) := by
    by_cases hi : i = 0
    · simp [hi]
    rw [he _ _ (by omega)]
  have hh : T h j (A' i (j - 1)) = T h j (A i (j - 1)) := by
    by_cases hj : j = 0
    · simp [hj]
    rw [he _ _ (by omega)]
  rw [hg, hh]

private theorem held_B {A : ℕ → ℕ → Ch p X} {ε : ℝ} {k i j : ℕ}
    (hg : Isometry g) (hh : Isometry h)
    (hrow : 0 < i → Step g i (D (i - 1) j) (D i j))
    (hcol : 0 < j → Step h j (D i (j - 1)) (D i j))
    (hprev : ∀ a b, a ≤ i → b ≤ j → a + b ≤ k → Held (D a b) ε (a + b + 1) (A a b))
    (hij : i + j = k + 1) :
    Held (D i j) ε (i + j) (B g h A i j) := by
  unfold B
  refine Held.add ?_ (held_smul _ ?_)
  · by_cases hi : i = 0
    · rw [hi, T_zero]
      exact held_zero
    have hs := hprev (i - 1) j (by omega) le_rfl (by omega)
    rw [show i - 1 + j + 1 = i + j by omega] at hs
    exact held_T hg (hrow (by omega)) hs
  · by_cases hj : j = 0
    · rw [hj, T_zero]
      exact held_zero
    have hs := hprev i (j - 1) le_rfl (by omega) (by omega)
    rw [show i + (j - 1) + 1 = i + j by omega] at hs
    exact held_T hh (hcol (by omega)) hs

private theorem build_layers
    (hg : Isometry g) (hh : Isometry h)
    (hgp : ∀ x, (g^[p]) x = x) (hhp : ∀ x, (h^[p]) x = x)
    (hc : Function.Commute g h) (hx : x0 ∈ D 0 0)
    (hrow : ∀ i j, i ≤ m → j ≤ n → 0 < i → Step g i (D (i - 1) j) (D i j))
    (hcol : ∀ i j, i ≤ m → j ≤ n → 0 < j → Step h j (D i (j - 1)) (D i j))
    (hf : ∀ i j, i ≤ m → j ≤ n → 0 < i + j → Fills p (D i j))
    (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℕ → ℕ → Ch p X, A 0 0 = pt x0 ∧
      (∀ i j, i ≤ m → j ≤ n → i + j ≤ k → Held (D i j) ε (i + j + 1) (A i j)) ∧
      ∀ i j, i ≤ m → j ≤ n → 0 < i + j → i + j ≤ k → bd (A i j) = B g h A i j := by
  induction k generalizing ε with
  | zero =>
    refine ⟨fun _ _ => pt x0, rfl, ?_, ?_⟩
    · intro i j _ _ hij
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      exact Held.pt hx he
    · intro i j _ _ hpos hij
      omega
  | succ k ih =>
    obtain ⟨δ, hδ, hδε, hfill⟩ := uniform_filling hf he
    obtain ⟨A, hbase, hsmall, hbd⟩ := ih hδ
    have fill (i j : ℕ) : ∃ F : Ch p X, i ≤ m → j ≤ n → i + j = k + 1 →
        Held (D i j) ε (i + j + 1) F ∧ bd F = B g h A i j := by
      by_cases hin : i ≤ m ∧ j ≤ n ∧ i + j = k + 1
      · obtain ⟨hi, hj, hij⟩ := hin
        have hB : Held (D i j) δ (i + j) (B g h A i j) :=
          held_B hg hh (hrow i j hi hj) (hcol i j hi hj)
            (fun a b ha hb => hsmall a b (ha.trans hi) (hb.trans hj)) hij
        have hz : bd (B g h A i j) = 0 :=
          bd_B hgp hhp hc hbase (fun a b ha hb hp hk =>
            hbd a b (ha.trans hi) (hb.trans hj) hp (by omega))
        obtain ⟨F, hF⟩ := hfill i j hi hj (by omega) (i + j) _ hB hz
        exact ⟨F, fun _ _ _ => hF⟩
      exact ⟨0, fun hi hj hij => (hin ⟨hi, hj, hij⟩).elim⟩
    choose F hF using fill
    let A' (i j : ℕ) := if i + j ≤ k then A i j else F i j
    have hold (i j : ℕ) (hle : i + j ≤ k) : A' i j = A i j := if_pos hle
    refine ⟨A', (hold 0 0 (by omega)).trans hbase, ?_, ?_⟩
    · intro i j hi hj hij
      by_cases hle : i + j ≤ k
      · rw [hold i j hle]
        exact (hsmall i j hi hj hle).mono (Set.Subset.refl _) hδε
      rw [show A' i j = F i j from if_neg hle]
      exact (hF i j hi hj (by omega)).1
    · intro i j hi hj hp hij
      rw [B_agree hold hij]
      by_cases hle : i + j ≤ k
      · rw [hold i j hle]
        exact hbd i j hi hj hp hle
      rw [show A' i j = F i j from if_neg hle]
      exact (hF i j hi hj (by omega)).2

/-- The construction works on every finite rectangle, including a single row
or column. No filling assumption is required at the initial point. -/
theorem build_rectangle
    (hg : Isometry g) (hh : Isometry h)
    (hgp : ∀ x, (g^[p]) x = x) (hhp : ∀ x, (h^[p]) x = x)
    (hc : Function.Commute g h) (hx : x0 ∈ D 0 0)
    (hrow : ∀ i j, i ≤ m → j ≤ n → 0 < i → Step g i (D (i - 1) j) (D i j))
    (hcol : ∀ i j, i ≤ m → j ≤ n → 0 < j → Step h j (D i (j - 1)) (D i j))
    (hf : ∀ i j, i ≤ m → j ≤ n → 0 < i + j → Fills p (D i j))
    {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℕ → ℕ → Ch p X, A 0 0 = pt x0 ∧
      (∀ i j, i ≤ m → j ≤ n → Held (D i j) ε (i + j + 1) (A i j)) ∧
      ∀ i j, i ≤ m → j ≤ n → 0 < i + j → bd (A i j) = B g h A i j := by
  obtain ⟨A, ha, hs, hb⟩ := build_layers hg hh hgp hhp hc hx hrow hcol hf (m + n) he
  exact ⟨A, ha, fun i j hi hj => hs i j hi hj (Nat.add_le_add hi hj),
    fun i j hi hj hp => hb i j hi hj hp (Nat.add_le_add hi hj)⟩

#print axioms held_T
#print axioms build_rectangle

end GrossCrossings.Directional.LensGrid32
