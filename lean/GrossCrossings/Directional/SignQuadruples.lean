import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic

/-!
# Ordered distinct quadruples of normalized sign rows

The first column is fixed at all plus. The remaining columns are
indexed by an arbitrary finite type. We count actual ordered arrays,
requiring the four rows to be distinct. An order-four column may
occur anywhere. We move it to the fixed initial column by a bijection.
-/

namespace GrossCrossings.Directional.SignQuadruples

open Finset

abbrev Column := Fin 4 → Bool

def sign (x : Bool) : ℤ := if x then 1 else -1

def pair (β x : Column) : ℤ := ∑ i, sign (β i) * sign (x i)

def allowed (modFour : Bool) (β : Column) : Prop :=
  if modFour then 4 ∣ ∑ i, sign (β i) else ∑ i, sign (β i) = 0

def A (x : Column) : Prop := sign (x 0) + sign (x 1) = sign (x 2) + sign (x 3)
def B (x : Column) : Prop := sign (x 0) + sign (x 2) = sign (x 1) + sign (x 3)
def C (x : Column) : Prop := sign (x 0) + sign (x 3) = sign (x 1) + sign (x 2)
def D (x : Column) : Prop := sign (x 0) + sign (x 1) + sign (x 2) + sign (x 3) = 0

instance (x : Column) : Decidable (A x) := by unfold A; infer_instance
instance (x : Column) : Decidable (B x) := by unfold B; infer_instance
instance (x : Column) : Decidable (C x) := by unfold C; infer_instance
instance (x : Column) : Decidable (D x) := by unfold D; infer_instance
instance (f : Bool) (x : Column) : Decidable (allowed f x) := by unfold allowed; infer_instance

private theorem equations : ∀ f : Bool, ∀ β : Column, allowed f β →
    (∀ x, pair β x = 0 ↔ A x) ∨ (∀ x, pair β x = 0 ↔ B x) ∨
    (∀ x, pair β x = 0 ↔ C x) ∨ (f = true ∧ ∀ x, pair β x = 0 ↔ D x) := by
  decide +kernel

private theorem witnesses : ∀ f : Bool,
    (∃ β, allowed f β ∧ ∀ x, A x → pair β x = 0) ∧
    (∃ β, allowed f β ∧ ∀ x, B x → pair β x = 0) ∧
    (∃ β, allowed f β ∧ ∀ x, C x → pair β x = 0) ∧
    (f = true → ∃ β, allowed f β ∧ ∀ x, D x → pair β x = 0) := by
  intro f
  refine ⟨⟨fun i => decide (i < 2), ?_⟩, ⟨fun i => decide (i % 2 = 0), ?_⟩,
    ⟨fun i => decide (i = 0 ∨ i = 3), ?_⟩, fun hf => ⟨fun _ => true, ?_⟩⟩
  all_goals cases f <;> first | contradiction | decide +kernel

private theorem repeat_forces_pair : ∀ i j : Fin 4, i ≠ j →
    (∀ x : Column, (A x ∨ B x ∨ C x ∨ D x) → x i = x j → A x ∧ B x) ∨
    (∀ x : Column, (A x ∨ B x ∨ C x ∨ D x) → x i = x j → A x ∧ C x) ∨
    (∀ x : Column, (A x ∨ B x ∨ C x ∨ D x) → x i = x j → B x ∧ C x) := by
  decide +kernel

private theorem pair_forces_repeat :
    (∃ i j : Fin 4, i ≠ j ∧ ∀ x : Column, A x → B x → x i = x j) ∧
    (∃ i j : Fin 4, i ≠ j ∧ ∀ x : Column, A x → C x → x i = x j) ∧
    (∃ i j : Fin 4, i ≠ j ∧ ∀ x : Column, B x → C x → x i = x j) := by
  decide +kernel

variable {ι : Type*}

/-- The four labels are ordered. Their common initial sign is omitted. -/
def Distinct (X : ι → Column) : Prop := Function.Injective (fun i j => X j i)

/-- A signed zero relation. The omitted first column is all plus.
Passing `false` imposes exact equality in every column. Passing `true`
tests only that first column modulo four. -/
def Relation (f : Bool) (X : ι → Column) : Prop :=
  ∃ β, allowed f β ∧ ∀ j, pair β (X j) = 0

private theorem relation_iff (f : Bool) (X : ι → Column) :
    Relation f X ↔ (∀ j, A (X j)) ∨ (∀ j, B (X j)) ∨ (∀ j, C (X j)) ∨
      (f = true ∧ ∀ j, D (X j)) := by
  constructor
  · rintro ⟨β, hβ, h⟩
    rcases equations f β hβ with ha|hb|hc|⟨hf, hd⟩
    · exact Or.inl (fun j => (ha _).mp (h j))
    · exact Or.inr (Or.inl (fun j => (hb _).mp (h j)))
    · exact Or.inr (Or.inr (Or.inl (fun j => (hc _).mp (h j))))
    · exact Or.inr (Or.inr (Or.inr ⟨hf, fun j => (hd _).mp (h j)⟩))
  · obtain ⟨a, b, c, d⟩ := witnesses f
    rintro (ha|hb|hc|⟨hf, hd⟩)
    · obtain ⟨β, hβ, h⟩ := a
      exact ⟨β, hβ, fun j => h _ (ha j)⟩
    · obtain ⟨β, hβ, h⟩ := b
      exact ⟨β, hβ, fun j => h _ (hb j)⟩
    · obtain ⟨β, hβ, h⟩ := c
      exact ⟨β, hβ, fun j => h _ (hc j)⟩
    · obtain ⟨β, hβ, h⟩ := d hf
      exact ⟨β, hβ, fun j => h _ (hd j)⟩

/-- For an admissible array the only repetitions are intersections of
two of the three exact equations. -/
private theorem distinct_iff {X : ι → Column}
    (h : ∀ j, A (X j) ∨ B (X j) ∨ C (X j) ∨ D (X j)) :
    Distinct X ↔ ¬ (((∀ j, A (X j)) ∧ (∀ j, B (X j))) ∨
      ((∀ j, A (X j)) ∧ (∀ j, C (X j))) ∨ ((∀ j, B (X j)) ∧ (∀ j, C (X j)))) := by
  constructor
  · intro hin
    obtain ⟨a, b, c⟩ := pair_forces_repeat
    rintro (⟨ha, hb⟩|⟨ha,hc⟩|⟨hb,hc⟩)
    · obtain ⟨i,j,hij,he⟩ := a
      exact hij (hin (funext fun k => he _ (ha k) (hb k)))
    · obtain ⟨i,j,hij,he⟩ := b
      exact hij (hin (funext fun k => he _ (ha k) (hc k)))
    · obtain ⟨i,j,hij,he⟩ := c
      exact hij (hin (funext fun k => he _ (hb k) (hc k)))
  · intro hn i j he
    by_contra hij
    apply hn
    rcases repeat_forces_pair i j hij with ha|hb|hc
    · exact Or.inl (forall_and.mp (fun k => ha _ (h k) (congrFun he k)))
    · exact Or.inr (Or.inl (forall_and.mp (fun k => hb _ (h k) (congrFun he k))))
    · exact Or.inr (Or.inr (forall_and.mp (fun k => hc _ (h k) (congrFun he k))))

noncomputable section

private def flag (p : Prop) : ℕ := by
  classical
  exact if p then 1 else 0

private theorem indicators (a b c d : Prop) (f : Bool) :
    flag ((a ∨ b ∨ c ∨ (f = true ∧ d)) ∧ ¬ ((a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c))) +
        2 * (flag (a ∧ b) + flag (a ∧ c) + flag (b ∧ c)) +
        (if f then flag (a ∧ d) + flag (b ∧ d) + flag (c ∧ d) + flag (a ∧ b ∧ c ∧ d)
          else 0) =
      flag a + flag b + flag c + 3 * flag (a ∧ b ∧ c) +
        (if f then flag d + flag (a ∧ b ∧ d) + flag (a ∧ c ∧ d) + flag (b ∧ c ∧ d)
          else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    cases f <;> simp [flag, ha, hb, hc, hd]

private theorem success (f : Bool) (X : ι → Column) :
    Relation f X ∧ Distinct X ↔
      ((∀ j, A (X j)) ∨ (∀ j, B (X j)) ∨ (∀ j, C (X j)) ∨ (f = true ∧ ∀ j, D (X j))) ∧
      ¬ (((∀ j, A (X j)) ∧ (∀ j, B (X j))) ∨ ((∀ j, A (X j)) ∧ (∀ j, C (X j))) ∨
        ((∀ j, B (X j)) ∧ (∀ j, C (X j)))) := by
  rw [relation_iff]
  apply and_congr_right
  intro h
  apply distinct_iff
  intro j
  rcases h with ha|hb|hc|⟨_, hd⟩
  · exact Or.inl (ha j)
  · exact Or.inr (Or.inl (hb j))
  · exact Or.inr (Or.inr (Or.inl (hc j)))
  · exact Or.inr (Or.inr (Or.inr (hd j)))

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The finite event, with the four labels required to be distinct. -/
def event (f : Bool) : Finset (ι → Column) := by
  classical
  exact univ.filter fun X => Relation f X ∧ Distinct X

private theorem sum_flag {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ x, flag (p x)) = (univ.filter p).card := by
  calc
    _ = ∑ x, if p x then 1 else 0 := by
      refine sum_congr rfl ?_
      intro x _
      by_cases h : p x <;> simp [h, flag]
    _ = _ := by rw [sum_boole, Nat.cast_id]

private theorem count_event (f : Bool) :
    (∑ X : ι → Column, flag (Relation f X ∧ Distinct X)) = (event ι f).card := by
  classical
  exact sum_flag (fun X : ι → Column => Relation f X ∧ Distinct X)

private theorem pattern (p : Column → Prop) [DecidablePred p] :
    (∑ X : ι → Column, flag (∀ j, p (X j))) = (univ.filter p).card ^ Fintype.card ι := by
  classical
  have he : (univ.filter fun X : ι → Column => ∀ j, p (X j)) =
      Fintype.piFinset (fun _ : ι => univ.filter p) := by
    ext X
    simp [Fintype.mem_piFinset]
  rw [sum_flag (fun X : ι → Column => ∀ j, p (X j)), he, Fintype.card_piFinset, prod_const,
    card_univ]


/-- Local counts for the intersections in the inclusion-exclusion identity. -/
private theorem cardA : (univ.filter A).card = 6 := by
  decide +kernel

private theorem cardB : (univ.filter B).card = 6 := by
  decide +kernel

private theorem cardC : (univ.filter C).card = 6 := by
  decide +kernel

private theorem cardD : (univ.filter D).card = 6 := by
  decide +kernel

private theorem cardAB : (univ.filter (fun x => A x ∧ B x)).card = 4 := by
  decide +kernel

private theorem cardAC : (univ.filter (fun x => A x ∧ C x)).card = 4 := by
  decide +kernel

private theorem cardAD : (univ.filter (fun x => A x ∧ D x)).card = 4 := by
  decide +kernel

private theorem cardBC : (univ.filter (fun x => B x ∧ C x)).card = 4 := by
  decide +kernel

private theorem cardBD : (univ.filter (fun x => B x ∧ D x)).card = 4 := by
  decide +kernel

private theorem cardCD : (univ.filter (fun x => C x ∧ D x)).card = 4 := by
  decide +kernel

private theorem cardABC : (univ.filter (fun x => A x ∧ B x ∧ C x)).card = 2 := by
  decide +kernel

private theorem cardABD : (univ.filter (fun x => A x ∧ B x ∧ D x)).card = 2 := by
  decide +kernel

private theorem cardACD : (univ.filter (fun x => A x ∧ C x ∧ D x)).card = 2 := by
  decide +kernel

private theorem cardBCD : (univ.filter (fun x => B x ∧ C x ∧ D x)).card = 2 := by
  decide +kernel

private theorem cardABCD : (univ.filter (fun x => A x ∧ B x ∧ C x ∧ D x)).card = 0 := by
  decide +kernel

private theorem combined (f : Bool) :
    (event ι f).card + 6 * 4 ^ Fintype.card ι +
      (if f then 3 * 4 ^ Fintype.card ι + 0 ^ Fintype.card ι else 0) =
    3 * 6 ^ Fintype.card ι + 3 * 2 ^ Fintype.card ι +
      (if f then 6 ^ Fintype.card ι + 3 * 2 ^ Fintype.card ι else 0) := by
  have step (X : ι → Column) :=
    indicators (∀ j, A (X j)) (∀ j, B (X j)) (∀ j, C (X j)) (∀ j, D (X j)) f
  have h := sum_congr (s₁ := univ) rfl (fun (X : ι → Column) _ => step X)
  simp_rw [← success] at h
  cases f <;> simp only [Bool.false_eq_true, if_false, if_true, sum_add_distrib,
    ← mul_sum, count_event, ← forall_and, pattern, add_zero,
    pattern ι (fun x => A x ∧ B x),
    pattern ι (fun x => A x ∧ C x),
    pattern ι (fun x => A x ∧ D x),
    pattern ι (fun x => B x ∧ C x),
    pattern ι (fun x => B x ∧ D x),
    pattern ι (fun x => C x ∧ D x),
    pattern ι (fun x => A x ∧ B x ∧ C x),
    pattern ι (fun x => A x ∧ B x ∧ D x),
    pattern ι (fun x => A x ∧ C x ∧ D x),
    pattern ι (fun x => B x ∧ C x ∧ D x),
    pattern ι (fun x => A x ∧ B x ∧ C x ∧ D x),
    cardA, cardB, cardC, cardD, cardAB, cardAC, cardAD, cardBC, cardBD, cardCD,
    cardABC, cardABD, cardACD, cardBCD, cardABCD] at h ⊢ <;> omega

/-- Exact integer relation. There are `#ι` free columns in addition to
the normalized first column. The formula is valid also for `#ι = 0,1`. -/
theorem exact_count :
    (event ι false).card + 6 * 4 ^ Fintype.card ι =
      3 * 6 ^ Fintype.card ι + 3 * 2 ^ Fintype.card ι := by
  simpa using combined ι false

/-- If only the fixed column is tested modulo four, one more
equation is allowed. The count includes the exact case. -/
theorem mod_four_count [Nonempty ι] :
    (event ι true).card + 9 * 4 ^ Fintype.card ι =
      4 * 6 ^ Fintype.card ι + 6 * 2 ^ Fintype.card ι := by
  have h := combined ι true
  rw [if_pos rfl, if_pos rfl, zero_pow (Fintype.card_pos (α := ι)).ne'] at h
  omega

end

section Modular

variable {κ : Type*}

/-- The omitted initial column is indexed by `none`. -/
def normalized (X : κ → Column) : Option κ → Column
  | none => fun _ => true
  | some j => X j

/-- Check the signed relation separately modulo every local order. -/
def LocalRelation (N : Option κ → ℕ) (X : κ → Column) : Prop :=
  ∃ β, ∀ j, (N j : ℤ) ∣ pair β (normalized X j)

private theorem not_four {N : ℕ} (h : 3 ≤ N) (h' : N ≠ 4) (β x : Column) :
    (N : ℤ) ∣ pair β x ↔ pair β x = 0 := by
  refine ⟨fun hd => ?_, fun he => he ▸ dvd_zero _⟩
  by_contra hn
  have hle : ∀ b c : Column, (pair b c).natAbs ≤ 4 := by decide +kernel
  have hc := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hd)
  rw [Int.natAbs_natCast] at hc
  have h₃ : N = 3 := by have := hle β x; omega
  subst N
  have hex : ∀ b c : Column, (3 : ℤ) ∣ pair b c → pair b c = 0 := by decide +kernel
  exact hn (hex β x hd)

private theorem initial (β : Column) :
    pair β (fun _ => true) = ∑ i, sign (β i) := by
  simp [pair, sign]

private theorem option_forall (p : Option κ → Prop) :
    (∀ o, p o) ↔ p none ∧ ∀ i, p (some i) :=
  ⟨fun h => ⟨h none, fun i => h (some i)⟩, fun h o => by cases o; exact h.1; exact h.2 _⟩

theorem local_exact (N : Option κ → ℕ) (X : κ → Column) (hN : ∀ i, 3 ≤ N i)
    (h : ∀ i, N i ≠ 4) : LocalRelation N X ↔ Relation false X := by
  apply exists_congr
  intro β
  simp only [not_four (hN _) (h _), option_forall, normalized, initial, allowed,
    Bool.false_eq_true, if_false]

/-- Multiplication of four signs, represented as Boolean values. -/
private def mix (x y : Column) : Column := fun i => x i == y i

private theorem pair_mix (β x y : Column) :
    pair (mix β y) (mix x y) = pair β x := by
  unfold pair
  apply sum_congr rfl
  intro i _
  unfold mix
  cases β i <;> cases x i <;> cases y i <;> decide

private theorem mix_twice (x y : Column) : mix (mix x y) y = x := by
  funext i
  unfold mix
  cases x i <;> cases y i <;> decide

variable [DecidableEq κ]

/-- Swap the selected and initial columns and then renormalize each row. -/
private def switch (a : Option κ) (X : κ → Column) : κ → Column :=
  fun i => mix (normalized X (Equiv.swap none a (some i))) (normalized X a)

private theorem normalize_switch (a : Option κ) (X : κ → Column) (i : Option κ) :
    normalized (switch a X) i =
      mix (normalized X (Equiv.swap none a i)) (normalized X a) := by
  cases i with
  | none => funext k; simp [normalized, mix]
  | some => rfl

private theorem switch_twice (a : Option κ) : Function.Involutive (switch a) := by
  intro X
  funext i
  rw [switch, normalize_switch, normalize_switch, Equiv.swap_apply_self,
    Equiv.swap_apply_right]
  have he : mix (normalized X none) (normalized X a) = normalized X a := by
    funext k
    rw [mix]
    change (true == _) = _
    cases normalized X a k <;> rfl
  rw [he, mix_twice]
  rfl

private theorem switch_distinct (a : Option κ) {X : κ → Column} (h : Distinct X) :
    Distinct (switch a X) := by
  have aux {Y : κ → Column} {i j : Fin 4} (he : (fun k => Y k i) = fun k => Y k j)
      (k : Option κ) : normalized Y k i = normalized Y k j := by
    cases k with
    | none => rfl
    | some l => exact congrFun he l
  intro i j he
  apply h
  rw [← switch_twice a X]
  funext k
  change switch a (switch a X) k i = switch a (switch a X) k j
  have hxy := aux (Y := switch a X) (i := i) (j := j) he
  generalize switch a X = Y at hxy ⊢
  simp only [switch, mix, hxy]

private theorem local_order_four (N : Option κ → ℕ) (X : κ → Column) (hN : ∀ i, 3 ≤ N i)
    {a : Option κ} (ha : N a = 4) (hu : ∀ j, N j = 4 → j = a) :
    LocalRelation N X ↔ Relation true (switch a X) := by
  have step (β : Column) : (∀ j, (N j : ℤ) ∣ pair β (normalized X j)) ↔
      (allowed true (mix β (normalized X a)) ∧
        ∀ j, pair (mix β (normalized X a)) (switch a X j) = 0) := by
    rw [← (Equiv.swap none a).forall_congr_right, option_forall, Equiv.swap_apply_left, ha]
    apply and_congr
    · have h₀ : (∑ i, sign (mix β (normalized X a) i)) = pair β (normalized X a) := by
        rw [← initial]
        change pair _ (normalized (switch a X) none) = _
        rw [normalize_switch, pair_mix, Equiv.swap_apply_left]
      simp [allowed, h₀]
    · apply forall_congr'
      intro j
      have hn : N (Equiv.swap none a (some j)) ≠ 4 := by
        intro h
        have h' := hu _ h
        apply Option.some_ne_none j
        exact (Equiv.swap none a).injective (h'.trans (Equiv.swap_apply_left _ _).symm)
      rw [not_four (hN _) hn]
      change _ ↔ pair _ (mix _ (normalized X a)) = 0
      rw [pair_mix]
  constructor
  · rintro ⟨β, hβ⟩
    exact ⟨_, (step β).mp hβ⟩
  · rintro ⟨β, hβ⟩
    refine ⟨mix β (normalized X a), (step _).mpr ?_⟩
    rw [mix_twice]
    exact hβ

variable [Fintype κ]

/-- Ordered distinct normalized rows meeting every local congruence. -/
noncomputable def localEvent (N : Option κ → ℕ) : Finset (κ → Column) := by
  classical
  exact univ.filter fun X => LocalRelation N X ∧ Distinct X

theorem count_no_four (N : Option κ → ℕ) (hN : ∀ i, 3 ≤ N i) (h : ∀ i, N i ≠ 4) :
    (localEvent N).card + 6 * 4 ^ Fintype.card κ =
      3 * 6 ^ Fintype.card κ + 3 * 2 ^ Fintype.card κ := by
  classical
  have he : localEvent N = event κ false := by
    ext X
    simp [localEvent, event, local_exact N X hN h]
  rw [he]
  exact exact_count κ

/-- The order-four correction is independent of the position of that
column. Pairwise coprimality ensures it can occur at most once. -/
theorem count_with_four [Nonempty κ] (N : Option κ → ℕ) (hN : ∀ i, 3 ≤ N i)
    (hp : Pairwise (fun i j => (N i).Coprime (N j))) (h : ∃ i, N i = 4) :
    (localEvent N).card + 9 * 4 ^ Fintype.card κ =
      4 * 6 ^ Fintype.card κ + 6 * 2 ^ Fintype.card κ := by
  classical
  obtain ⟨a, ha⟩ := h
  have hu (j) (hj : N j = 4) : j = a := by
    by_contra hne
    have hn : (N j).Coprime (N a) := hp hne
    rw [hj, ha] at hn
    exact (by decide : ¬Nat.Coprime 4 4) hn
  have equiv (X : κ → Column) : X ∈ localEvent N ↔ switch a X ∈ event κ true := by
    have hd : Distinct X ↔ Distinct (switch a X) :=
      ⟨switch_distinct a, fun h => by simpa only [switch_twice a X] using switch_distinct a h⟩
    simp only [localEvent, event, mem_filter, mem_univ, true_and, local_order_four N X hN ha hu, hd]
  have hc : (localEvent N).card = (event κ true).card := by
    refine card_bij (fun X _ => switch a X) (fun X hX => (equiv X).mp hX)
      (fun _ _ _ _ he => (switch_twice a).injective he) ?_
    intro Y hY
    exact ⟨switch a Y, (equiv _).mpr (by rwa [switch_twice a Y]), switch_twice a Y⟩
  rw [hc]
  exact mod_four_count κ

end Modular
end GrossCrossings.Directional.SignQuadruples
