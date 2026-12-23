import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a marked arithmetic sample to independent marks

Use coordinates in each cell so that the same mark and the same integral
translation can be tested on its reference shape. The comparison uses
a pointwise length distortion bound and the joint masses of cells and
marks. This file proves a finite criterion. Its arithmetic discrepancy
is an input that has to be estimated on the chosen sample.
-/

namespace GrossCrossings.Directional.ThreeCycle

open Finset Real
open scoped Classical

noncomputable section

abbrev Vec := Fin 3 → ℝ

/-- The first sign is positive. The other m signs give 2^m labels on
m+1 inputs. The integer translate tests every lift of a signed sum. -/
def lift {m : ℕ} (x : Fin (m+1) → Vec) (σ : Fin m → Bool) (n : Fin 3 → ℤ) : Vec :=
  fun j => x 0 j + (∑ i, if σ i then x i.succ j else -x i.succ j) + (n j : ℝ)

def hits {m : ℕ} (L : Vec → ℝ) (x : Fin (m+1) → Vec) (u : ℝ) : ℕ :=
  (univ.filter fun σ : Fin m → Bool => ∃ n, L (lift x σ n) ≤ u).card

theorem hits_le {m : ℕ} (L : Vec → ℝ) (x : Fin (m+1) → Vec) (u : ℝ) :
    hits L x u ≤ 2^m := by
  unfold hits
  exact (card_filter_le _ _).trans (by simp)

/-- Every witness on the smaller ball supplies the same sign label
and integral translate after distortion. -/
theorem hits_move {m : ℕ} {L R : Vec → ℝ} {δ : ℝ} (h : ∀ v, L v ≤ exp δ * R v)
    (x : Fin (m+1) → Vec) (u : ℝ) :
    hits R x u ≤ hits L x (exp δ * u) := by
  apply card_le_card
  intro σ hσ
  obtain ⟨hσ, n, hn⟩ := mem_filter.mp hσ
  exact mem_filter.mpr ⟨hσ, n, (h _).trans (mul_le_mul_of_nonneg_left hn (exp_pos δ).le)⟩

def Distortion (δ : ℝ) (L R : Vec → ℝ) : Prop :=
  (∀ v, L v ≤ exp δ * R v) ∧ (∀ v, R v ≤ exp δ * L v)

theorem hits_between {m : ℕ} {L R : Vec → ℝ} {δ : ℝ} (h : Distortion δ L R)
    (x : Fin (m+1) → Vec) (u : ℝ) :
    hits R x (exp (-δ) * u) ≤ hits L x u ∧ hits L x u ≤ hits R x (exp δ * u) := by
  refine ⟨?_, hits_move h.2 x u⟩
  have a := hits_move h.1 x (exp (-δ) * u)
  rwa [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at a

variable {Ω B A : Type*} [Fintype Ω] [Fintype B] [Fintype A]

/-- Weighted statistic with the given deterministic choice of mark. -/
def selected (w : Ω → ℝ) (mark : Ω → A) (f : Ω → A → ℝ) : ℝ :=
  ∑ ω, w ω * f ω (mark ω)

/-- Weighted statistic with a fresh uniform mark on each shape.
A can be the full product of the nonzero residue grids. -/
def independent (w : Ω → ℝ) (f : Ω → A → ℝ) : ℝ :=
  ∑ ω, w ω * ((∑ a, f ω a) / Fintype.card A)

omit [Fintype A] in
theorem selected_mono {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (mark : Ω → A)
    {f g : Ω → A → ℝ} (h : ∀ ω a, f ω a ≤ g ω a) :
    selected w mark f ≤ selected w mark g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω _) (hw ω)

theorem independent_mono {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    {f g : Ω → A → ℝ} (h : ∀ ω a, f ω a ≤ g ω a) :
    independent w f ≤ independent w g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sum_le_sum fun a _ => h ω a) (Nat.cast_nonneg _)) (hw ω)

variable [DecidableEq B] [DecidableEq A]

def mass (w : Ω → ℝ) (bin : Ω → B) (mark : Ω → A) (b : B) (a : A) : ℝ :=
  ∑ ω, if bin ω = b ∧ mark ω = a then w ω else 0

def total (w : Ω → ℝ) (bin : Ω → B) (b : B) : ℝ :=
  ∑ ω, if bin ω = b then w ω else 0

def discrepancy (w : Ω → ℝ) (bin : Ω → B) (mark : Ω → A) : ℝ :=
  (∑ b, ∑ a, |mass w bin mark b a - total w bin b / Fintype.card A|) / 2

theorem discrepancy_nonneg (w : Ω → ℝ) (bin : Ω → B) (mark : Ω → A) :
    0 ≤ discrepancy w bin mark := by
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

omit [Fintype B] in
theorem mass_sum (w : Ω → ℝ) (bin : Ω → B) (mark : Ω → A) (b : B) :
    ∑ a, mass w bin mark b a = total w bin b := by
  unfold mass total
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : bin ω = b <;> simp [h]

theorem selected_bins (w : Ω → ℝ) (bin : Ω → B) (mark : Ω → A) (f : B → A → ℝ) :
    selected w mark (fun ω => f (bin ω)) =
      ∑ b, ∑ a, mass w bin mark b a * f b a := by
  have h (b : B) : (∑ a, mass w bin mark b a * f b a) =
      ∑ ω, if bin ω = b then w ω * f b (mark ω) else 0 := by
    unfold mass
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    by_cases hb : bin ω = b <;> simp [hb, ite_mul]
  simp_rw [h]
  rw [sum_comm]
  simp [selected]

omit [DecidableEq A] in
theorem independent_bins (w : Ω → ℝ) (bin : Ω → B) (f : B → A → ℝ) :
    independent w (fun ω => f (bin ω)) =
      ∑ b, ∑ a, (total w bin b / Fintype.card A) * f b a := by
  simp_rw [← mul_sum, div_mul_eq_mul_div, mul_div_assoc, total, sum_mul]
  rw [sum_comm]
  simp [independent, ite_mul]

variable [Nonempty A]

/-- Centering at C/2 gives the total variation constant. No conditional
division by a cell mass is needed, even for empty cells. -/
theorem compare_bins (w : Ω → ℝ) (bin : Ω → B) (mark : Ω → A)
    (f : B → A → ℝ) {C : ℝ} (hf : ∀ b a, 0 ≤ f b a ∧ f b a ≤ C) :
    |selected w mark (fun ω => f (bin ω)) - independent w (fun ω => f (bin ω))| ≤
      C * discrepancy w bin mark := by
  let d (b : B) (a : A) := mass w bin mark b a - total w bin b / Fintype.card A
  have hd (b : B) : (∑ a, d b a) = 0 := by
    have hn : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [d, sum_sub_distrib, mass_sum, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hn, sub_self]
  have hb (b : B) :
      |(∑ a, mass w bin mark b a * f b a) -
        ∑ a, (total w bin b / Fintype.card A) * f b a| ≤
        (C/2) * ∑ a, |d b a| := by
    have h : (∑ a, mass w bin mark b a * f b a) -
        (∑ a, (total w bin b / Fintype.card A) * f b a) =
        ∑ a, d b a * (f b a - C/2) := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib (f := fun a => d b a * f b a), ← sum_mul, hd, zero_mul, sub_zero]
      simp [d, sub_mul, sum_sub_distrib]
    rw [h, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (abs_le.mpr ⟨by linarith [(hf b a).1], by linarith [(hf b a).2]⟩) (abs_nonneg _)
  rw [selected_bins, independent_bins, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun b _ => hb b).trans ?_)
  rw [← mul_sum, discrepancy]
  dsimp only [d]
  exact le_of_eq (by ring)

variable {m : ℕ}

/-- A statistic of the count, evaluated on one shape and one mark. -/
def observe {T : Type*} (grid : A → Fin (m+1) → Vec) (φ : ℕ → ℝ)
    (L : T → Vec → ℝ) (u : ℝ) (t : T) (a : A) : ℝ :=
  φ (hits (L t) (grid a) u)

/-- The comparison goes through the reference shape once in each direction.
The deterministic and independent experiments end on the same actual shapes. -/
theorem compare (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (bin : Ω → B) (mark : Ω → A)
    (grid : A → Fin (m+1) → Vec) (L : Ω → Vec → ℝ) (R : B → Vec → ℝ)
    {δ : ℝ} (hd : ∀ ω, Distortion δ (L ω) (R (bin ω))) (u : ℝ)
    (φ : ℕ → ℝ) (hφ : Monotone φ) {C : ℝ} (hc : ∀ n ≤ 2^m, 0 ≤ φ n ∧ φ n ≤ C) :
    independent w (observe grid φ L (exp (-2 * δ) * u)) - C * discrepancy w bin mark ≤
      selected w mark (observe grid φ L u) ∧
    selected w mark (observe grid φ L u) ≤
      independent w (observe grid φ L (exp (2 * δ) * u)) + C * discrepancy w bin mark := by
  have h (t : ℝ) := abs_le.mp (compare_bins w bin mark (observe grid φ R t)
    (fun b a => hc _ (hits_le (R b) (grid a) t)))
  have h₁ : independent w (observe grid φ L (exp (-2 * δ) * u)) ≤
      independent w (fun ω => observe grid φ R (exp (-δ) * u) (bin ω)) := by
    apply independent_mono hw
    intro ω a
    apply hφ
    have hh := hits_move (hd ω).2 (grid a) (exp (-2 * δ) * u)
    rwa [← mul_assoc, ← exp_add, show δ + -2 * δ = -δ by ring] at hh
  have h₂ : selected w mark (fun ω => observe grid φ R (exp (-δ) * u) (bin ω)) ≤
      selected w mark (observe grid φ L u) :=
    selected_mono hw mark fun ω a => hφ (hits_between (hd ω) (grid a) u).1
  have h₃ : selected w mark (observe grid φ L u) ≤
      selected w mark (fun ω => observe grid φ R (exp δ * u) (bin ω)) :=
    selected_mono hw mark fun ω a => hφ (hits_between (hd ω) (grid a) u).2
  have h₄ : independent w (fun ω => observe grid φ R (exp δ * u) (bin ω)) ≤
      independent w (observe grid φ L (exp (2 * δ) * u)) := by
    apply independent_mono hw
    intro ω a
    apply hφ
    have hh := hits_move (hd ω).1 (grid a) (exp δ * u)
    rwa [← mul_assoc, ← exp_add, ← two_mul] at hh
  constructor
  · linarith only [h₁, h₂, (h (exp (-δ) * u)).1]
  · linarith only [h₃, h₄, (h (exp δ * u)).2]

/-- The count of ordered distinct r-tuples has amplification at most M^r,
where M=2^m is the number of sign labels. -/
theorem moments (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (bin : Ω → B) (mark : Ω → A)
    (grid : A → Fin (m+1) → Vec) (L : Ω → Vec → ℝ) (R : B → Vec → ℝ)
    {δ : ℝ} (hd : ∀ ω, Distortion δ (L ω) (R (bin ω))) (u : ℝ) (r : ℕ) :
    let φ := fun n : ℕ => (n.descFactorial r : ℝ)
    let err := ((2:ℝ)^m)^r * discrepancy w bin mark
    independent w (observe grid φ L (exp (-2 * δ) * u)) - err ≤
      selected w mark (observe grid φ L u) ∧
    selected w mark (observe grid φ L u) ≤
      independent w (observe grid φ L (exp (2 * δ) * u)) + err := by
  apply compare w hw bin mark grid L R hd u
  · intro i j hij
    exact Nat.cast_le.mpr (Nat.descFactorial_le r hij)
  · intro n hn
    refine ⟨Nat.cast_nonneg _, ?_⟩
    exact_mod_cast (Nat.descFactorial_le r hn).trans (Nat.descFactorial_le_pow (2^m) r)

/-- Even ignoring the partition, the uniform mass of marks never attained
is a lower bound on the full discrepancy. -/
theorem missing (w : Ω → ℝ) (bin : Ω → B) (mark : Ω → A) :
    (∑ ω, w ω) * (1 - ((univ.image mark).card : ℝ) / Fintype.card A) ≤
      discrepancy w bin mark := by
  let T := univ.image mark
  let f : B → A → ℝ := fun _ a => if a ∈ T then 1 else 0
  have hf (b : B) (a : A) : 0 ≤ f b a ∧ f b a ≤ 1 := by
    unfold f
    split <;> norm_num
  have hs : selected w mark (fun ω => f (bin ω)) = ∑ ω, w ω := by
    unfold selected
    exact sum_congr rfl fun ω _ => by
      have h : mark ω ∈ T := mem_image_of_mem mark (mem_univ ω)
      simp [f, h]
  have hi : independent w (fun ω => f (bin ω)) =
      (∑ ω, w ω) * ((T.card : ℝ) / Fintype.card A) := by
    unfold independent
    rw [sum_mul]
    refine sum_congr rfl fun ω _ => ?_
    have ht : (univ.filter fun a => a ∈ T) = T := by ext a; simp
    have he : ∑ a, f (bin ω) a = (T.card : ℝ) := by
      unfold f
      rw [← sum_filter, ht, sum_const, nsmul_eq_mul, mul_one]
    rw [he]
  have h := (abs_le.mp (compare_bins w bin mark f hf)).2
  rw [hs, hi, one_mul, ← mul_one (∑ ω, w ω), mul_assoc, one_mul, ← mul_sub] at h
  exact h

/-- A necessary sample-size condition for total variation transfer. -/
theorem support_bound (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (bin : Ω → B) (mark : Ω → A) :
    (∑ ω, w ω) * (1 - (Fintype.card Ω : ℝ) / Fintype.card A) ≤
      discrepancy w bin mark := by
  refine le_trans ?_ (missing w bin mark)
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (sum_nonneg fun ω _ => hw ω)
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  exact card_image_le.trans (le_of_eq card_univ)

end

end GrossCrossings.Directional.ThreeCycle
