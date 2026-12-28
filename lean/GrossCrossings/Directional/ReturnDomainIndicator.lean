import GrossCrossings.Directional.ReturnDomainLimits

/-! # Stability of the cofactor test away from the limiting boundary

At any continuity point of the limiting indicator, even when the tested
coordinates move, the original cofactor test eventually agrees with (H6).
-/

namespace GrossCrossings.Directional.ReturnDomain

open Filter Topology Set
noncomputable section

def event (s r l : ℝ) : Set Space :=
  {w | ∀ i, diagonal i s r l w ≤ Real.exp (2*s/3)}

def regular (w : Space) : Prop :=
  w ∈ domain → ∀ i, limitValue i w < 2/3

theorem regular_of_ne {w : Space} (h : ∀ i, limitValue i w ≠ 2/3) :
    regular w := fun hw i => lt_of_le_of_ne ((mem_domain_iff w).mp hw i) (h i)

private def step (w : Space) (i : Fin 3) (t : ℝ) : Space :=
  (w.1, w.2.1 + ![-t,0,t] i, w.2.2 + ![0,-t,0] i)

private theorem step_value (w : Space) (i : Fin 3) (t : ℝ) :
    limitValue i (step w i t) = limitValue i w + t := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with hi | hi | hi <;>
    subst i <;> simp only [step, limitValue, Matrix.cons_val] <;> ring

private theorem step_tendsto (w : Space) (i : Fin 3) :
    Tendsto (step w i) (𝓝[>] 0) (𝓝 w) := by
  have hc : Continuous (step w i) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with hi | hi | hi <;>
      subst i <;> unfold step <;> simp only [Matrix.cons_val] <;> fun_prop
  have he : step w i 0 = w := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with hi | hi | hi <;>
      subst i <;> simp [step]
  simpa only [he] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem regular_of_continuousAt {w : Space}
    (hc : ContinuousAt (domain.indicator (fun _ => (1:ℝ))) w) :
    regular w := by
  intro hw i
  have hl := hc.tendsto.comp (step_tendsto w i)
  rw [indicator_of_mem hw] at hl
  obtain ⟨t, ht, hpos⟩ := ((hl.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))).and
    (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  have hh : step w i t ∈ domain := by
    by_contra he
    simp [indicator_of_notMem he] at ht
  have hv := (mem_domain_iff _).mp hh i
  rw [step_value] at hv
  change 0 < t at hpos
  linarith only [hpos, hv]

variable {ι : Type*} {f : Filter ι} {s r l : ι → ℝ} {u : ι → Space} {w : Space}

theorem eventually_event_iff (hs : Tendsto s f (𝓝 0)) (hu : Tendsto u f (𝓝 w))
    (hpos : ∀ᶠ j in f, 0 < s j) (hr : ∀ᶠ j in f, r j ≠ 0)
    (hd : ∀ᶠ j in f, (frame (s j) (r j) (l j) (u j)).det = (r j)^3)
    (hw : regular w) : ∀ᶠ j in f, u j ∈ event (s j) (r j) (l j) ↔ w ∈ domain := by
  have ht := tendsto_threshold hs hpos
  have hc (i) := tendsto_diagonal i hs hu hpos hr hd
  by_cases ha : w ∈ domain
  · have hh : ∀ᶠ j in f, ∀ i, diagonal i (s j) (r j) (l j) (u j) ≤ Real.exp (2*s j/3) := by
      apply eventually_all.mpr
      intro i
      filter_upwards [(hc i).eventually_lt ht (hw ha i), hpos] with j hj hjp
      linarith only [(div_lt_div_iff_of_pos_right hjp).mp hj]
    exact hh.mono fun _ hj => iff_of_true hj ha
  · have hn := mt (mem_domain_iff w).mpr ha
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    filter_upwards [ht.eventually_lt (hc i) hi, hpos] with j hj hjp
    refine iff_of_false (fun he => ?_) ha
    have hv : diagonal i (s j) (r j) (l j) (u j) ≤ Real.exp (2*s j/3) := he i
    linarith only [hv, (div_lt_div_iff_of_pos_right hjp).mp hj]

theorem tendsto_indicator (hs : Tendsto s f (𝓝 0)) (hu : Tendsto u f (𝓝 w))
    (hpos : ∀ᶠ j in f, 0 < s j) {p : ι → ℕ}
    (hp : ∀ᶠ j in f, 0 < p j)
    (hr : ∀ᶠ j in f, r j ^ 3 = 2*(p j : ℝ))
    (hd : ∀ᶠ j in f, (frame (s j) (r j) (l j) (u j)).det = 2*(p j : ℝ))
    (hc : ContinuousAt (domain.indicator (fun _ => (1:ℝ))) w) :
    Tendsto (fun j => (event (s j) (r j) (l j)).indicator (fun _ => (1:ℝ)) (u j))
      f (𝓝 (domain.indicator (fun _ => (1:ℝ)) w)) := by
  have hr' : ∀ᶠ j in f, r j ≠ 0 := by
    filter_upwards [hp, hr] with j hj he
    intro hz
    have hp' : (0:ℝ) < p j := by exact_mod_cast hj
    rw [hz] at he
    linarith only [hp', he]
  have hd' := (hd.and hr).mono (fun j hj => hj.1.trans hj.2.symm)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_event_iff hs hu hpos hr' hd' (regular_of_continuousAt hc)]
    with j hj
  by_cases he : w ∈ domain
  · rw [indicator_of_mem he, indicator_of_mem (hj.mpr he)]
  · rw [indicator_of_notMem he, indicator_of_notMem (mt hj.mp he)]

end
end GrossCrossings.Directional.ReturnDomain
