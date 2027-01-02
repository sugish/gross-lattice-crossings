import GrossCrossings.Directional.LensData46
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

/-! # Exact minimum of the two arithmetic detection tests

Both tests have the same least parameter. The input consists only of
the three block comparisons for `E`. The function `k + e p k` may drop.
We use minimality at the preceding block and a separate increasing
lower bound for the cost of the full test.
-/

namespace GrossCrossings.Directional.LensOpt46

open LensData46

variable {p A d : ℕ}

theorem e_mul (hp : p.Prime) (k : ℕ) :
    (p-1) * e p k = (p.digits ((p-1)*k)).sum := by
  let _ : Fact p.Prime := ⟨hp⟩
  unfold e
  rw [Nat.mul_sub, sub_one_mul_padicValNat_factorial (p := p)]
  exact Nat.sub_sub_self (Nat.digit_sum_le _ _)

theorem e_eq_digits (hp : p.Prime) (k : ℕ) :
    e p k = (p.digits ((p-1)*k)).sum / (p-1) := by
  have h := hp.two_le
  rw [← e_mul hp, Nat.mul_div_cancel_left _ (show 0 < p - 1 by omega)]

theorem e_add_val (hp : p.Prime) (k : ℕ) :
    e p k + padicValNat p ((p-1)*k).factorial = k := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := hp.two_le
  apply Nat.sub_add_cancel
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p - 1 by omega)
  rw [sub_one_mul_padicValNat_factorial (p := p)]
  exact Nat.sub_le _ _

theorem e_growth (hp : p.Prime) {a b : ℕ} (h : a ≤ b) :
    e p b + a ≤ e p a + b := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hd : padicValNat p ((p-1)*a).factorial ≤ padicValNat p ((p-1)*b).factorial := by
    apply (padicValNat_dvd_iff_le (p := p) (Nat.factorial_ne_zero _)).mp
    apply dvd_trans _ (Nat.factorial_dvd_factorial (Nat.mul_le_mul_left _ h))
    exact (padicValNat_dvd_iff_le (p := p) (Nat.factorial_ne_zero _)).mpr le_rfl
  have := e_add_val hp a
  have := e_add_val hp b
  omega

private theorem exists_block (p A : ℕ) : ∃ k : ℕ, A ≤ k + e p k + 1 :=
  ⟨A, by omega⟩

/-- The first block meeting the necessary inequality. -/
noncomputable def K (p A : ℕ) : ℕ := Nat.find (exists_block p A)

noncomputable def gamma (p A : ℕ) : ℕ := A - (K p A + e p (K p A))

noncomputable def first (p A : ℕ) : ℕ := p*(p-1)*K p A + (p-1)*gamma p A

noncomputable def cut (p A : ℕ) : ℕ := (p^2-1)*K p A + (p-1)*gamma p A

theorem K_spec (p A : ℕ) : A ≤ K p A + e p (K p A) + 1 :=
  Nat.find_spec (exists_block p A)

theorem K_min {k : ℕ} (h : A ≤ k + e p k + 1) : K p A ≤ k :=
  Nat.find_min' (exists_block p A) h

theorem K_lt (p : ℕ) (hA : 1 ≤ A) : K p A < A := by
  have h : K p A ≤ A - 1 := K_min (by omega)
  omega

theorem gamma_le (p A : ℕ) : gamma p A ≤ 1 := by
  have := K_spec p A
  unfold gamma
  omega

theorem K_add_e_le (hp : p.Prime) (A : ℕ) : K p A + e p (K p A) ≤ A := by
  by_cases hk : K p A = 0
  · simp [hk, e]
  have hl : K p A - 1 + e p (K p A - 1) + 1 < A := by
    by_contra! h
    have := K_min h
    omega
  have := e_growth hp (Nat.sub_le (K p A) 1)
  omega

theorem K_add_e_gamma (hp : p.Prime) (A : ℕ) :
    K p A + e p (K p A) + gamma p A = A :=
  Nat.add_sub_of_le (K_add_e_le hp A)

private theorem W_eq (hp3 : 3 ≤ p) : p^2-1 = p*(p-1)+(p-1) := by
  rw [pow_two, Nat.mul_sub, Nat.mul_one]
  have := Nat.mul_le_mul_left p (show 1 ≤ p by omega)
  omega

theorem cut_le (hp : p.Prime) (hp3 : 3 ≤ p) (hA : 1 ≤ A) :
    cut p A ≤ (p^2-1)*A := by
  have _ := K_lt p hA
  have hgrowth := K_add_e_gamma hp A
  have hW : p-1 ≤ p^2-1 := by rw [W_eq hp3]; omega
  unfold cut
  calc
    _ ≤ (p^2-1) * K p A + (p^2-1) * gamma p A :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hW) _
    _ = (p^2-1) * (K p A + gamma p A) := by rw [Nat.mul_add]
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem P_gt (hp3 : 3 ≤ p) : p-1 < p*(p-1) :=
  by
    have := Nat.mul_lt_mul_of_pos_right (show 1 < p by omega) (show 0 < p-1 by omega)
    simpa only [Nat.one_mul] using this

theorem first_div (hp3 : 3 ≤ p) (A : ℕ) :
    first p A / (p*(p-1)) = K p A := by
  have h := P_gt hp3
  have ht : (p-1)*gamma p A < p*(p-1) := by
    have := Nat.mul_le_mul_left (p-1) (gamma_le p A)
    omega
  unfold first
  rw [Nat.mul_add_div (show 0 < p*(p-1) by omega), Nat.div_eq_of_lt ht, Nat.add_zero]

theorem first_cost (hp3 : 3 ≤ p) (A : ℕ) :
    first p A + first p A / p = cut p A := by
  have ht : (p-1)*gamma p A < p := by
    have := Nat.mul_le_mul_left (p-1) (gamma_le p A)
    omega
  unfold first cut
  rw [W_eq hp3, Nat.mul_assoc p (p-1), Nat.mul_add_div (show 0 < p by omega),
    Nat.div_eq_of_lt ht]
  ring

theorem first_spec (hp : p.Prime) (hp3 : 3 ≤ p) (A : ℕ)
    (h2 : ∀ k b, b < p-1 → E p (p*(p-1)*k+b) = e p k)
    (h3 : ∀ k, E p (p*(p-1)*k+(p-1)) = e p k + 1) :
    first p A / (p*(p-1)) + E p (first p A) = A := by
  rw [first_div hp3]
  have h := K_add_e_gamma hp A
  have hg := gamma_le p A
  rcases (show gamma p A = 0 ∨ gamma p A = 1 by omega) with hγ | hγ
  · unfold first
    rw [hγ, Nat.mul_zero, h2 _ _ (by omega)]
    omega
  · unfold first
    rw [hγ, Nat.mul_one, h3]
    omega

private theorem hit_block {k b : ℕ} (hb : b < p*(p-1))
    (h1 : ∀ k b, b < p*(p-1) → E p (p*(p-1)*k+b) ≤ e p k + 1)
    (h : A ≤ k + E p (p*(p-1)*k+b)) : K p A ≤ k := by
  have := h1 k b hb
  apply K_min
  omega

/-- Every successful index lies at or beyond the first constructed one. -/
theorem first_le (hp3 : 3 ≤ p)
    (h1 : ∀ k b, b < p*(p-1) → E p (p*(p-1)*k+b) ≤ e p k + 1)
    (h2 : ∀ k b, b < p-1 → E p (p*(p-1)*k+b) = e p k)
    {i : ℕ} (h : A ≤ i/(p*(p-1)) + E p i) : first p A ≤ i := by
  let k := i/(p*(p-1))
  let b := i%(p*(p-1))
  have he : p*(p-1)*k+b = i := Nat.div_add_mod _ _
  have hP := P_gt hp3
  have hb : b < p*(p-1) := Nat.mod_lt _ (by omega)
  have hh : A ≤ k + E p (p*(p-1)*k+b) := by rw [he]; exact h
  have hk := hit_block hb h1 hh
  have hg := Nat.mul_le_mul_left (p-1) (gamma_le p A)
  unfold first
  rcases hk.eq_or_lt with ha | ha
  · rw [ha]
    by_cases ht : b < p-1
    · rw [h2 k b ht, ← ha] at hh
      have hz : gamma p A = 0 := Nat.sub_eq_zero_of_le hh
      rw [hz, Nat.mul_zero]
      omega
    · omega
  · have h' := Nat.mul_le_mul_left (p*(p-1)) (show K p A + 1 ≤ k from ha)
    rw [Nat.mul_add, Nat.mul_one] at h'
    omega

private theorem cost_growth (hp : p.Prime) (hp3 : 3 ≤ p)
    {a k : ℕ} (hk : a ≤ k) :
    p*(p-1)*a + (p-1)*e p k ≤ p*(p-1)*k + (p-1)*e p a := by
  have h1 := Nat.mul_le_mul_left (p-1) (e_growth hp hk)
  rw [Nat.mul_add, Nat.mul_add] at h1
  have hP := (P_gt hp3).le
  have h2 := Nat.mul_le_mul_left (p*(p-1)-(p-1)) hk
  rw [Nat.sub_mul _ _ a, Nat.sub_mul (p*(p-1)) (p-1) k] at h2
  have h3 := Nat.mul_le_mul_right a hP
  have h4 := Nat.mul_le_mul_right k hP
  omega

private theorem cut_add (hp : p.Prime) (hp3 : 3 ≤ p) (A : ℕ) :
    cut p A + (p-1)*e p (K p A) = p*(p-1)*K p A + (p-1)*A := by
  have he := congrArg (fun x => (p-1)*x) (K_add_e_gamma hp A)
  unfold cut
  rw [W_eq hp3, ← he]
  ring

/-- A successful full relation must be at least as expensive, even if its
index is beyond the initial segment. -/
theorem cut_le_full (hp : p.Prime) (hp3 : 3 ≤ p)
    (h1 : ∀ k b, b < p*(p-1) → E p (p*(p-1)*k+b) ≤ e p k + 1)
    (h2 : ∀ k b, b < p-1 → E p (p*(p-1)*k+b) = e p k)
    {i : ℕ} (hid : i ≤ d)
    (h : A ≤ min (i/(p*(p-1))) ((d-i)/(p-1)) + E p i) : cut p A ≤ d := by
  let k := i/(p*(p-1))
  let b := i%(p*(p-1))
  have he : p*(p-1)*k+b = i := Nat.div_add_mod _ _
  have hP := P_gt hp3
  have hb : b < p*(p-1) := Nat.mod_lt _ (by omega)
  have hh : A ≤ k + E p (p*(p-1)*k+b) := by rw [he]; unfold k; omega
  have hk := hit_block hb h1 hh
  have hE : (p-1)*E p i ≤ (p-1)*e p k + b := by
    rw [← he]
    by_cases ht : b < p-1
    · rw [h2 k b ht]
      omega
    · have h' := Nat.mul_le_mul_left (p-1) (h1 k b hb)
      rw [Nat.mul_add, Nat.mul_one] at h'
      omega
  have hcost := Nat.mul_le_mul_left (p-1) (show A ≤ (d-i)/(p-1) + E p i by omega)
  rw [Nat.mul_add] at hcost
  have hq := Nat.mul_div_le (d-i) (p-1)
  have hlin := cost_growth hp hp3 hk
  have hcut := cut_add hp hp3 A
  omega

theorem head_implies_full (p A d : ℕ)
    (h : ∃ i, i+i/p ≤ d ∧ A ≤ i/(p*(p-1)) + E p i) :
    ∃ i, i ≤ d ∧ A ≤ min (i/(p*(p-1))) ((d-i)/(p-1)) + E p i := by
  obtain ⟨i,hi,ha⟩ := h
  have hq : i/(p*(p-1)) ≤ (d-i)/(p-1) := by
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right (by omega)
  exact ⟨i, le_trans (Nat.le_add_right _ _) hi, by rwa [min_eq_left hq]⟩

theorem head_iff (hp : p.Prime) (hp3 : 3 ≤ p) (hA : 1 ≤ A)
    (h1 : ∀ k b, b < p*(p-1) → E p (p*(p-1)*k+b) ≤ e p k + 1)
    (h2 : ∀ k b, b < p-1 → E p (p*(p-1)*k+b) = e p k)
    (h3 : ∀ k, E p (p*(p-1)*k+(p-1)) = e p k + 1) :
    (∃ i, i+i/p ≤ d ∧ A ≤ i/(p*(p-1)) + E p i) ↔ cut p A ≤ d := by
  have := cut_le hp hp3 hA
  constructor
  · rintro ⟨i,hi,ha⟩
    have he := first_le hp3 h1 h2 ha
    rw [← first_cost hp3]
    exact le_trans (Nat.add_le_add he (Nat.div_le_div_right he)) hi
  · intro h
    exact ⟨first p A, by rwa [first_cost hp3], (first_spec hp hp3 A h2 h3).ge⟩

theorem full_iff (hp : p.Prime) (hp3 : 3 ≤ p) (hA : 1 ≤ A)
    (h1 : ∀ k b, b < p*(p-1) → E p (p*(p-1)*k+b) ≤ e p k + 1)
    (h2 : ∀ k b, b < p-1 → E p (p*(p-1)*k+b) = e p k)
    (h3 : ∀ k, E p (p*(p-1)*k+(p-1)) = e p k + 1) :
    (∃ i, i ≤ d ∧ A ≤ min (i/(p*(p-1))) ((d-i)/(p-1)) + E p i) ↔ cut p A ≤ d := by
  constructor
  · rintro ⟨i,hi,ha⟩
    exact cut_le_full hp hp3 h1 h2 hi ha
  · intro h
    exact head_implies_full _ _ _ ((head_iff hp hp3 hA h1 h2 h3).mpr h)

#print axioms e_eq_digits
#print axioms first_le
#print axioms head_iff
#print axioms full_iff

end GrossCrossings.Directional.LensOpt46
