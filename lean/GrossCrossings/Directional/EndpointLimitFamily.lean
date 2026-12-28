import GrossCrossings.Directional.EndpointLimitRows

/-!
# Prime endpoint bounds for Fourier sums of integer rows

The two analytic inputs in Estimates are the low-frequency approximation
at primes and the middle-frequency saving on each interval of integers.
The rows, weights and cutoffs can vary between intervals at the same scale.
-/

namespace GrossCrossings.Directional.EndpointLimit

open Filter Finset Arrival
open scoped Topology
noncomputable section

structure Family where
  rows : ℝ → ℕ → Finset Row
  z : ℝ → ℕ → ℝ
  Q : ℝ → ℕ → ℝ
  ordered : ∀ᶠ P in atTop, ∀ n : ℕ, z P n ≤ Q P n

namespace Family

abbrev Weight := ℝ → ℕ → Row → ℝ

def square (w : Weight) : Weight := fun P p r => (w P p r)^2

def select (M : Family) : Family := by
  classical
  exact { M with rows := fun P p => (M.rows P p).filter Row.selected }

def hits (M : Family) (P : ℝ) (p : ℕ) : Finset Row :=
  (M.rows P p).filter fun r => r.hit p

def count (M : Family) (w : Weight) : Count :=
  fun P p => ∑ r ∈ M.hits P p, w P p r

def sumBand (M : Family) (w : Weight) (take : ℝ → ℕ → ℝ → Bool) : Signal :=
  fun P p => ∑ r ∈ M.rows P p, (w P p r : ℂ) * r.band p (take P p)

def low (M : Family) (w : Weight) : Signal :=
  M.sumBand w (fun P p d => decide (d ≤ M.z P p))

def middle (M : Family) (w : Weight) : Signal :=
  M.sumBand w (fun P p d => decide (M.z P p < d ∧ d ≤ M.Q P p))

def high (M : Family) (w : Weight) : Signal :=
  M.sumBand w (fun P p d => decide (M.Q P p < d))

/-- Fourier inversion row by row, valid at every integer in the sample. -/
theorem decomposition (M : Family) (w : Weight) {P : ℝ} (p : ℕ) (h : M.z P p ≤ M.Q P p) :
    ↑(M.count w P p) = M.low w P p + M.middle w P p + M.high w P p := by
  unfold count hits low middle high sumBand
  rw [sum_filter, Complex.ofReal_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [← mul_add, ← mul_add, ← r.split p (M.z P p) (M.Q P p) h]
  by_cases hh : r.hit p <;> simp [hh]

structure Estimates (M : Family) (w : Weight) (main : Count) where
  C : ℝ
  δ : ℝ
  hc : 0 ≤ C
  hd : 0 < δ
  uniform : ∀ᶠ P in atTop, ∀ p ∈ dyadic P, ‖M.low w P p - ↑(main P p)‖^2 ≤ C/P^δ
  intervals : ∀ᶠ P in atTop, LocalSaving (M.middle w) P C δ

def Estimates.bands {M : Family} {w : Weight} {main : Count} (s : Estimates M w main) :
    Bands (M.count w) main (M.high w) where
  low := M.low w
  middle := M.middle w
  C := s.C
  δ := s.δ
  hc := s.hc
  hd := s.hd
  decomposition := M.ordered.mono fun _ h p _ => M.decomposition w p (h p)
  uniform := s.uniform
  localSaving := s.intervals

/-- (P1) for all rows of the given family. -/
theorem unrestricted {M : Family} {w : Weight} {a b : ℝ}
    (ha : 0 ≤ a) (hb : a^2 < b) (hw : ∀ᶠ P in atTop, ∀ p ∈ dyadic P, ∀ r ∈ M.rows P p, 0 ≤ w P p r)
    (sf : Estimates M w (fun _ _ => a)) (sg : Estimates M (square w) (fun _ _ => b)) :
    ((radius a b ^ 2 : ℝ) : EReal) ≤
      liminf (fun P => ((ms (dyadic P) (M.high w P) +
        ms (dyadic P) (M.high (square w) P) : ℝ) : EReal)) atTop := by
  refine p1 (S := M.hits) (w := w) ha hb ?_ sf.bands sg.bands
  filter_upwards [hw] with P h p hp r hr
  exact h p hp r (mem_filter.mp hr).1

/-- (P2) for the subfamily selected by the block entries modulo three. -/
theorem modThree {M : Family} {w : Weight} {a b : ℝ}
    (ha : 0 ≤ a) (hb : a^2 < b) (hw : ∀ᶠ P in atTop, ∀ p ∈ dyadic P, ∀ r ∈ M.rows P p, 0 ≤ w P p r)
    (hπ : Tendsto share atTop (𝓝 (1/2 : ℝ)))
    (sf : Estimates M.select w (restricted a))
    (sg : Estimates M.select (square w) (restricted b)) :
    ((radius (2/13*a) (2/13*b)^2 / 4 : ℝ) : EReal) ≤
      liminf (fun P => ((variance (dyadic P) (M.select.high w P) +
        variance (dyadic P) (M.select.high (square w) P) : ℝ) : EReal)) atTop := by
  classical
  refine p2 (S := M.select.hits) (w := w) ha hb ?_ ?_ hπ sf.bands sg.bands
  · filter_upwards [hw] with P h p hp r hr
    exact h p hp r (mem_filter.mp (mem_filter.mp hr).1).1
  · refine Eventually.of_forall fun P p _ r hr => ?_
    obtain ⟨hs, hh⟩ := mem_filter.mp hr
    exact r.localRow (mem_filter.mp hs).2 hh

end Family

end
end GrossCrossings.Directional.EndpointLimit
