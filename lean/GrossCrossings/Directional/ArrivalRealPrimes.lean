import GrossCrossings.Directional.ArrivalPrimes

/-!
# Real dyadic scales

For real P, the primes in (⌊P⌋,2⌊P⌋] form a subset of those in (P,2P].
The logarithmic loss due to rounding can therefore be bounded explicitly.
-/
namespace GrossCrossings.Directional.Arrival
open Real Filter Finset
open scoped Topology
noncomputable section

def dyadic (P : ℝ) : Finset ℕ := (Ioc ⌊P⌋₊ ⌊2*P⌋₊).filter Nat.Prime

theorem mem_dyadic {p : ℕ} {P : ℝ} (hP : 0 ≤ P) :
    p ∈ dyadic P ↔ p.Prime ∧ P < p ∧ (p:ℝ) ≤ 2*P := by
  rw [dyadic,mem_filter,mem_Ioc,and_comm,Nat.floor_lt hP,Nat.le_floor_iff (by positivity)]

theorem floor_subset {P : ℝ} (hP : 0 ≤ P) : population ⌊P⌋₊ ⊆ dyadic P := by
  intro p hp
  obtain ⟨hpr,hl,hr⟩ := mem_population.mp hp
  apply (mem_dyadic hP).mpr
  refine ⟨hpr,(Nat.floor_lt hP).mp hl,?_⟩
  have h : (p:ℝ) ≤ 2*(⌊P⌋₊:ℝ) := by exact_mod_cast hr
  exact h.trans (by gcongr; exact Nat.floor_le hP)

theorem dyadic_lower {P : ℝ} (hp : 8192 ≤ P) :
    log 4 / 24 * P ≤ (dyadic P).card * log P := by
  have hp0 : 0 ≤ P := by linarith
  have h := Nat.le_floor (show ((8192:ℕ):ℝ) ≤ P by norm_num; exact hp)
  have h' : (8192:ℝ) ≤ ⌊P⌋₊ := by exact_mod_cast h
  calc
    _ ≤ log 4 / 12 * (⌊P⌋₊:ℝ) := by
      have h2 : P ≤ 2 * (⌊P⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one P]
      linarith only [mul_le_mul_of_nonneg_left h2 (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))]
    _ ≤ _ := population_lower h
    _ ≤ _ := mul_le_mul (by exact_mod_cast card_le_card (floor_subset hp0))
      (Real.log_le_log (by linarith) (Nat.floor_le hp0))
      (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _)

theorem real_dyadic_vanishing {ι : Type*} {l : Filter ι}
    {P H : ι → ℝ} {S : ι → Finset ℕ} {C : ℝ}
    (hc : 1 ≤ C) (hP : Tendsto P l atTop)
    (hn : ∀ᶠ i in l, 0 ≤ H i)
    (hsmall : Tendsto (fun i => P i ^ (2/7:ℝ) * H i) l (𝓝 0))
    (hp : ∀ᶠ i in l, S i ⊆ dyadic (P i))
    (hw : ∀ᶠ i in l, ∀ p ∈ S i, Witness C (√(H i)) p) :
    Tendsto (fun i => ((S i).card : ℝ) / (dyadic (P i)).card) l (𝓝 0) := by
  refine vanishing_proportion (A := fun i => dyadic (P i)) (c := log 4 / 24) hc
    (div_pos (Real.log_pos (by norm_num)) (by norm_num)) hP hn hsmall ?_ hw ?_
  · filter_upwards [hP.eventually_ge_atTop 0,hp] with i h h' p h''
    exact (mem_dyadic h).mp (h' h'')
  · filter_upwards [hP.eventually_ge_atTop 8192] with i h
    exact dyadic_lower h

end
end GrossCrossings.Directional.Arrival
