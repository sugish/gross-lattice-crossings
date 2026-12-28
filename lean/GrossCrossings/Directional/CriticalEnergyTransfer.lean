import GrossCrossings.Directional.CriticalEnergy

/-!
# Finite transfer for the critical-width energy

The geometric estimates enter separately for each small divisor and
for each individual term in the complementary tail.
-/

namespace GrossCrossings.Directional.CriticalEnergy

open Finset ArithmeticFunction

noncomputable section

variable {ι : Type*} {D : ℕ}

/-- Each ordered pair in the union of the chosen graphs is counted once. -/
def graphMass (S : Finset ι) (w : ι → ℝ) (graph : ι → ι → Prop) : ℝ := by
  classical
  exact ∑ i ∈ S, ∑ t ∈ S, if graph i t then w i * w t else 0

theorem graph_bounds (D k : ℕ) (S : Finset ι) (Q : ι → ℤ)
    (w : ι → ℝ) (graph : ι → ι → Prop)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hg : ∀ i ∈ S, ∀ t ∈ S, graph i t → Q i = Q t) :
    0 ≤ graphMass S w graph ∧ graphMass S w graph ≤ collisions D k S Q w := by
  classical
  unfold graphMass collisions
  constructor
  · refine sum_nonneg fun i hi => sum_nonneg fun t ht => ?_
    split
    · exact mul_nonneg (hw i hi) (hw t ht)
    · exact le_rfl
  · refine sum_le_sum fun i hi => sum_le_sum fun t ht => ?_
    by_cases h : graph i t
    · rw [if_pos h, hg i hi t ht h, if_pos rfl]
    · rw [if_neg h]
      split
      · exact mul_nonneg (hw i hi) (hw t ht)
      · exact le_rfl

/-- The error after removing the totient main term. -/
theorem energy_error [NeZero D] (hD : Odd D) (S : Finset ι)
    (Q : ι → ℤ) (w : ι → ℝ) (G : ℝ)
    (hg : ∀ k ∈ D.divisors, G ≤ collisions D k S Q w) :
    |energy D S Q w - (D.totient : ℝ) / D * G| ≤
      ∑ k ∈ D.divisors, (collisions D k S Q w - G) / k := by
  rw [energy_eq hD, ← BlockUnit.totient_ratio (NeZero.ne D), sum_mul, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun k hk => ?_
  have hm : |(moebius k : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := k))
  have hk₀ : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
  rw [← mul_sub, abs_mul, abs_div, hk₀,
    abs_of_nonneg (sub_nonneg.mpr (hg k hk)), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (sub_nonneg.mpr (hg k hk)) hm)
    (Nat.cast_nonneg k)

/-- Finite small-divisor and large-divisor transfer. The bound on the
sum for a given k is only required over the rows divisible by k. -/
theorem split_transfer (A : Finset ℕ) (K : ℕ) (hK : 0 < K)
    (Z : ℕ → ℕ → ℝ) (W G M : ℕ → ℝ) (B τ : ℝ)
    (hA : ∀ n ∈ A, n ≠ 0)
    (hG : ∀ n ∈ A, 0 ≤ G n)
    (hM : ∀ n ∈ A, 0 ≤ M n)
    (ht : 0 ≤ τ)
    (he : ∀ n ∈ A, |W n - (n.totient : ℝ) / n * G n| ≤
      ∑ k ∈ n.divisors, (Z n k - G n) / k)
    (hs : ∀ k ∈ Icc 1 K, ∑ n ∈ A.filter (fun n => k ∣ n), (Z n k - G n) ≤ B)
    (hl : ∀ n ∈ A, ∀ k ∈ n.divisors, K < k →
      Z n k / k ≤ M n * (1 / (k : ℝ) + τ)) :
    (∑ n ∈ A, |W n - (n.totient : ℝ) / n * G n|) ≤
      B * (∑ k ∈ Icc 1 K, 1 / (k : ℝ)) +
        (∑ n ∈ A, (n.divisors.card : ℝ) * M n) * (1 / (K : ℝ) + τ) := by
  let f (n k : ℕ) := (Z n k - G n) / k
  have row (n : ℕ) (hn : n ∈ A) :
      (∑ k ∈ n.divisors, f n k) ≤
        (∑ k ∈ Icc 1 K, if k ∣ n then f n k else 0) +
          (n.divisors.card : ℝ) * M n * (1 / (K : ℝ) + τ) := by
    have hset : n.divisors.filter (fun k => k ≤ K) =
        (Icc 1 K).filter (fun k => k ∣ n) := by
      ext k
      rw [mem_filter, mem_filter, mem_Icc, Nat.mem_divisors]
      exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 (Nat.pos_of_ne_zero (hA n hn)), h.2⟩,
        h.1.1⟩, fun h => ⟨⟨h.2, hA n hn⟩, h.1.2⟩⟩
    rw [← sum_filter_add_sum_filter_not n.divisors (fun k => k ≤ K) (f n), hset, sum_filter]
    apply add_le_add_right
    let T := n.divisors.filter (fun k => ¬ k ≤ K)
    calc
      _ ≤ ∑ _k ∈ T, M n * (1 / (K : ℝ) + τ) := by
        refine sum_le_sum fun k hk => ?_
        obtain ⟨hk', hgt⟩ := mem_filter.mp hk
        have hlt := Nat.lt_of_not_ge hgt
        apply (div_le_div_of_nonneg_right (sub_le_self (Z n k) (hG n hn))
          (Nat.cast_nonneg k)).trans
        apply (hl n hn k hk' hlt).trans
        exact mul_le_mul_of_nonneg_left
          (add_le_add_left (one_div_le_one_div_of_le (by exact_mod_cast hK)
            (by exact_mod_cast hlt.le)) _) (hM n hn)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, ← mul_assoc]
        have hc : T.card ≤ n.divisors.card := card_le_card (filter_subset _ _)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (hM n hn)) (by positivity)
  apply (sum_le_sum he).trans
  apply (sum_le_sum row).trans
  rw [sum_add_distrib, ← sum_mul]
  apply add_le_add_left
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [← sum_filter, mul_one_div]
  simp only [f, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (hs k hk) (Nat.cast_nonneg k)

/-- Extend by zero for indexing a finite set of natural moduli. -/
def unitWeight (D : ℕ) (S : Finset ι) (Q : ι → ℤ) (w : ι → ℝ) : ℝ :=
  if h : D = 0 then 0 else
    letI : NeZero D := ⟨h⟩
    energy D S Q w

/-- Finite version of (3), including the reduction of the unit-frequency
weights to collisions. The two bounds hs and hl are geometric inputs. -/
theorem full_transfer (A : Finset ℕ) (K : ℕ) (hK : 0 < K)
    (S : ℕ → Finset ι) (Q : ℕ → ι → ℤ) (w : ℕ → ι → ℝ) (graph : ℕ → ι → ι → Prop)
    (M : ℕ → ℝ) (B τ : ℝ)
    (hA : ∀ n ∈ A, Odd n)
    (hw : ∀ n ∈ A, ∀ i ∈ S n, 0 ≤ w n i)
    (hg : ∀ n ∈ A, ∀ i ∈ S n, ∀ t ∈ S n, graph n i t → Q n i = Q n t)
    (hM : ∀ n ∈ A, 0 ≤ M n)
    (ht : 0 ≤ τ)
    (hs : ∀ k ∈ Icc 1 K, ∑ n ∈ A.filter (fun n => k ∣ n),
      (collisions n k (S n) (Q n) (w n) - graphMass (S n) (w n) (graph n)) ≤ B)
    (hl : ∀ n ∈ A, ∀ k ∈ n.divisors, K < k →
      collisions n k (S n) (Q n) (w n) / k ≤ M n * (1 / (k : ℝ) + τ)) :
    (∑ n ∈ A, |unitWeight n (S n) (Q n) (w n) -
      (n.totient : ℝ) / n * graphMass (S n) (w n) (graph n)|) ≤
      B * (∑ k ∈ Icc 1 K, 1 / (k : ℝ)) +
        (∑ n ∈ A, (n.divisors.card : ℝ) * M n) * (1 / (K : ℝ) + τ) := by
  have hpos (n : ℕ) (hn : n ∈ A) : n ≠ 0 := by
    obtain ⟨u, hu⟩ := hA n hn
    omega
  have hgr (n : ℕ) (hn : n ∈ A) (k : ℕ) :=
    graph_bounds n k (S n) (Q n) (w n) (graph n) (hw n hn) (hg n hn)
  refine split_transfer A K hK (fun n k => collisions n k (S n) (Q n) (w n))
    (fun n => unitWeight n (S n) (Q n) (w n))
    (fun n => graphMass (S n) (w n) (graph n)) M B τ hpos
    (fun n hn => (hgr n hn 1).1) hM ht ?_ hs hl
  intro n hn
  let : NeZero n := ⟨hpos n hn⟩
  rw [unitWeight, dif_neg (hpos n hn)]
  exact energy_error (hA n hn) (S n) (Q n) (w n) _ (fun k _ => (hgr n hn k).2)

/-- A symmetric binary block and its test vector. -/
structure Label where
  a : ℤ
  b : ℤ
  u : ℤ
  x : ℤ
  y : ℤ

def Label.form (r : Label) : ℤ :=
  r.b * r.x ^ 2 - 2 * r.u * r.x * r.y + r.a * r.y ^ 2

def sign (s : Bool) : ℤ := if s then -1 else 1

/-- Apply a permutation of the two axes and one sign per output axis. -/
def change (r : Label) (swap s t : Bool) : Label :=
  if swap then
    ⟨r.b, r.a, sign s * sign t * r.u, sign s * r.y, sign t * r.x⟩
  else
    ⟨r.a, r.b, sign s * sign t * r.u, sign s * r.x, sign t * r.y⟩

def signedGraph (r r' : Label) : Prop :=
  ∃ swap s t, r' = change r swap s t

theorem form_eq_of_signedGraph {r r' : Label} (h : signedGraph r r') :
    r.form = r'.form := by
  obtain ⟨swap, s, t, rfl⟩ := h
  cases swap <;> cases s <;> cases t <;> simp only [Label.form, change, sign,
    Bool.false_eq_true, ↓reduceIte] <;> ring

theorem signed_graph_bounds (D k : ℕ) (S : Finset Label) (w : Label → ℝ)
    (hw : ∀ r ∈ S, 0 ≤ w r) :
    0 ≤ graphMass S w signedGraph ∧
      graphMass S w signedGraph ≤ collisions D k S Label.form w :=
  graph_bounds D k S Label.form w signedGraph hw
    (fun _ _ _ _ h => form_eq_of_signedGraph h)

end

end GrossCrossings.Directional.CriticalEnergy
