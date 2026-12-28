import GrossCrossings.Directional.PrimeOrbitRate
import Mathlib.NumberTheory.PrimeCounting

/-! # Turning the ordinary prime number theorem into the dyadic denominator

The pinned Mathlib does not supply WeakPNT. We expose just the ordinary
prime counting asymptotic as an explicit argument. No estimate for a
short interval or a progression occurs in that argument.
-/

namespace GrossCrossings.Directional.PrimeOrbit
open Filter Arrival Real
open scoped Topology

noncomputable section

def PNT : Prop :=
  Tendsto (fun n : ℕ => (n.primeCounting : ℝ) * log n / n) atTop (𝓝 1)

theorem population_count (n : ℕ) :
    ((population n).card : ℝ) = ((2*n).primeCounting : ℝ) - n.primeCounting := by
  have hdis : Disjoint (population n) n.primesLE := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp h
    exact (mem_population.mp hp).2.1.not_ge (Nat.mem_primesLE.mp h).1
  have he : population n ∪ n.primesLE = (2*n).primesLE := by
    ext p
    rw [Finset.mem_union, mem_population, Nat.mem_primesLE, Nat.mem_primesLE]
    constructor
    · rintro (⟨hp,_,h⟩|⟨h,hp⟩)
      · exact ⟨h,hp⟩
      · exact ⟨by omega,hp⟩
    · rintro ⟨h,hp⟩
      exact (lt_or_ge n p).imp (fun e => ⟨hp,e,h⟩) (fun e => ⟨e,hp⟩)
  have hc := congrArg Finset.card he
  rw [Finset.card_union_of_disjoint hdis,Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting] at hc
  apply eq_sub_iff_add_eq.mpr
  exact_mod_cast hc

private theorem log_dyadic :
    Tendsto (fun n : ℕ => log n / log (2*(n:ℝ))) atTop (𝓝 1) := by
  have h2 : Tendsto (fun n : ℕ => log (2*(n:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have he : Tendsto (fun n : ℕ => log 2 / log (2*(n:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h2
  have hf := he.const_sub (1:ℝ)
  rw [sub_zero] at hf
  refine hf.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hnr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hlog := Real.log_pos (show 1 < 2*(n:ℝ) by linarith)
  apply (eq_div_iff hlog.ne').mpr
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hlog.ne',Real.log_mul (by norm_num) (by linarith)]
  ring

theorem PNT.population (h : PNT) :
    Tendsto (fun n => ((Arrival.population n).card : ℝ) / primeScale n) atTop (𝓝 1) := by
  unfold PNT at h
  have hn : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have ht := (((h.comp hn).const_mul (2:ℝ)).mul log_dyadic).sub h
  rw [show (2:ℝ)*1*1-1 = 1 by norm_num] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hnr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hlog := Real.log_pos (show 1 < 2*(n:ℝ) by linarith)
  rw [population_count,primeScale,div_div_eq_mul_div]
  simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat]
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  field_simp

/-- The bound for the upper limit of the fraction among all primes in
(n,2n]. Only the per-parity estimate and the ordinary PNT remain inputs. -/
theorem prime_cap {t C : ℝ} (ht : 0 ≤ t) (hpnt : PNT)
    (hB : ∀ᶠ n in atTop, Outer t (C * loss n) n) :
    limsup (share t) atTop ≤
      min 1 ((42/24 : ℝ) * ReturnVolume.coefficient * t^(7/2:ℝ)) := by
  have he : Tendsto (fun n => C * loss n) atTop (𝓝 0) := by
    simpa using loss_zero.const_mul C
  exact share_limsup_of_population ht hB he hpnt.population

end
end GrossCrossings.Directional.PrimeOrbit
