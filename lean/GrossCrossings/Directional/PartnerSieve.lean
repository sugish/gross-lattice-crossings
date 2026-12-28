import GrossCrossings.Directional.PartnerScaleAvoid
import GrossCrossings.Directional.BlockUnitInterval
import GrossCrossings.Directional.CriticalDensityRoot
import GrossCrossings.Directional.BlockUnitCRT

/-!
# A two-root sieve with an explicit remainder

The interval is open on the left and closed on the right. All endpoints
and all residue representatives may be negative. We keep the base
progression in the induction so that the parity constraint has no cost.
-/

open Finset

namespace GrossCrossings.Directional.PartnerSieve

open BlockUnit

noncomputable section

def roots (a b : ℤ) (p : ℕ) : Finset ℤ :=
  (Ico (0 : ℤ) p).filter fun x => (p : ℤ) ∣ a * b - x ^ 2

def sift (a b : ℤ) (l r : ℝ) (s : Finset ℕ) (m : ℕ) (v : ℤ) : Finset ℤ :=
  (progression l r m v).filter fun x => ∀ p ∈ s, ¬ (p : ℤ) ∣ a * b - x ^ 2

def density (a b : ℤ) (s : Finset ℕ) : ℝ :=
  ∏ p ∈ s, (1 - (#(roots a b p) : ℝ) / p)

variable {a b v : ℤ} {l r : ℝ} {p m : ℕ} {s : Finset ℕ}

theorem roots_bound (a b : ℤ) (hp : p.Prime) : #(roots a b p) ≤ 2 := by
  have h := CriticalDensity.two_root_count (roots a b p) hp
    (l := 0) (U := p-1) (a := a) (b := b)
    (fun x hx => by
      obtain ⟨hx₀,hx₁⟩ := mem_Ico.mp (mem_filter.mp hx).1
      omega) (fun _ hx => (mem_filter.mp hx).2)
  rw [Nat.div_eq_of_lt (by have := hp.pos; omega)] at h
  simpa using h

theorem mem_roots_mod (a b x : ℤ) (hp : p.Prime) :
    x % (p : ℤ) ∈ roots a b p ↔ (p : ℤ) ∣ a*b-x^2 := by
  have h : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have hx : x % (p : ℤ) ≡ x [ZMOD (p : ℤ)] := Int.emod_emod _ _
  rw [roots, mem_filter, and_iff_right (mem_Ico.mpr
    ⟨Int.emod_nonneg _ h.ne', Int.emod_lt_of_pos _ h⟩)]
  exact ((Int.ModEq.refl (a*b)).sub (hx.pow 2)).dvd_iff

/-- Parameterize one congruence class inside a progression, including m = 1. -/
private theorem refine_class (hc : m.Coprime p) (v t : ℤ) :
    ∃ w : ℤ, ∀ x : ℤ, (x ≡ v [ZMOD (m : ℤ)] ∧ x ≡ t [ZMOD (p : ℤ)]) ↔
      x ≡ w [ZMOD ((m*p : ℕ) : ℤ)] := by
  obtain ⟨z,hz⟩ := Int.mod_coprime hc
  let w := v + m*z*(t-v)
  have hm : v ≡ w [ZMOD (m : ℤ)] := by
    refine Int.modEq_iff_dvd.mpr ⟨z*(t-v), ?_⟩
    dsimp [w]
    ring
  have hp : w ≡ t [ZMOD (p : ℤ)] := by
    simpa [w] using (Int.ModEq.refl v).add (hz.mul_right (t-v))
  refine ⟨w,fun x => ?_⟩
  rw [Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul (by simpa using hc)]
  exact and_congr ⟨fun h => h.trans hm,fun h => h.trans hm.symm⟩
    ⟨fun h => h.trans hp.symm,fun h => h.trans hp⟩

private theorem step_count (a b : ℤ) (l r : ℝ) (s : Finset ℕ) (v : ℤ)
    (hp : p.Prime) (hc : m.Coprime p) :
    ∃ w : ℤ → ℤ, (#(sift a b l r (insert p s) m v) : ℝ) =
      #(sift a b l r s m v) -
        ∑ t ∈ roots a b p, (#(sift a b l r s (m*p) (w t)) : ℝ) := by
  choose w hw using refine_class hc v
  let A := sift a b l r s m v
  have hf (t : ℤ) (ht : t ∈ roots a b p) :
      A.filter (fun x => x % (p : ℤ) = t) = sift a b l r s (m*p) (w t) := by
    have ht' := mem_Ico.mp (mem_filter.mp ht).1
    have he (x : ℤ) : x % (p : ℤ) = t ↔ x ≡ t [ZMOD (p : ℤ)] := by
      rw [Int.ModEq, Int.emod_eq_of_lt ht'.1 ht'.2]
    ext x
    simp only [A, sift, mem_filter, mem_progression, he, ← hw]
    tauto
  have hi : sift a b l r (insert p s) m v =
      A.filter (fun x => x % (p : ℤ) ∉ roots a b p) := by
    ext x
    simp only [A,sift,mem_filter,mem_roots_mod a b x hp,forall_mem_insert]
    tauto
  refine ⟨w, ?_⟩
  rw [hi, ← sum_congr rfl (fun t ht => congrArg (fun B : Finset ℤ => (B.card : ℝ))
    (hf t ht))]
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  apply eq_sub_of_add_eq
  rw [← Nat.cast_add, add_comm]
  exact congrArg (fun n : ℕ => (n : ℝ)) (card_filter_add_card_filter_not (s := A) (fun x => x % (p : ℤ) ∈ roots a b p))

/-- A power of three is enough for a whole inclusion-exclusion, including
the repeated-root case. No lower bound on the length of the interval is used. -/
theorem count_error (a b : ℤ) (hlr : l ≤ r)
    (hs : ∀ p ∈ s, p.Prime) (hm : 0 < m) (hc : ∀ p ∈ s, m.Coprime p) (v : ℤ) :
    |(#(sift a b l r s m v) : ℝ) - (r-l) / m * density a b s| ≤ 3 ^ s.card := by
  induction s using Finset.induction_on generalizing m v with
  | empty =>
    simpa [density,sift] using progression_error hlr
      (show (0 : ℤ) < m by exact_mod_cast hm) v
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self ..)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hc' : ∀ q ∈ s, m.Coprime q := fun q hq => hc q (mem_insert_of_mem hq)
    have hc'' : ∀ q ∈ s, (m*p).Coprime q := by
      intro q hq
      have hn : p ≠ q := fun h => hps (h.symm ▸ hq)
      exact (hc' q hq).mul_left ((Nat.coprime_primes hp (hs' q hq)).mpr hn)
    obtain ⟨w,hw⟩ := step_count a b l r s v hp (hc p (mem_insert_self ..))
    let e (t : ℤ) := (#(sift a b l r s (m*p) (w t)) : ℝ) -
      (r-l) / ((m*p : ℕ) : ℝ) * density a b s
    have hb : |∑ t ∈ roots a b p, e t| ≤ 2 * (3:ℝ)^s.card := by
      calc
        _ ≤ ∑ t ∈ roots a b p, |e t| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ roots a b p, (3:ℝ)^s.card :=
          sum_le_sum fun t _ => ih hs' (Nat.mul_pos hm hp.pos) hc'' (w t)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast roots_bound a b hp)
            (by positivity)
    have hD : density a b (insert p s) =
        (1 - (#(roots a b p) : ℝ) / p) * density a b s := prod_insert hps
    have he :
        (#(sift a b l r (insert p s) m v) : ℝ) - (r-l) / m * density a b (insert p s) =
        ((#(sift a b l r s m v) : ℝ) - (r-l) / m * density a b s) -
        ∑ t ∈ roots a b p, e t := by
      simp only [hw,hD,e,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.cast_mul]
      have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
      have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
      field_simp
      ring
    rw [he,card_insert_of_notMem hps,pow_succ]
    apply (abs_sub _ _).trans
    linarith only [ih hs' hm hc' v, hb]

end
end GrossCrossings.Directional.PartnerSieve
