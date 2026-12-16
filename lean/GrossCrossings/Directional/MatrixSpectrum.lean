import GrossCrossings.Directional.WeakHalf
import GrossCrossings.Directional.InfiniteDirect
import GrossCrossings.Directional.PlaneLocal
import GrossCrossings.Directional.PlanePigeonhole

/-!
# The actual maximum over admissible polar matrices

The weak cover uses all integral congruences. For admissible matrices
the determinant identity makes each congruence unimodular. At large
primes the set of cutoffs is nonempty by the half-prime bound. Failure
at the preceding integer supplies a pair realizing the first excess.
-/

open Filter Topology
namespace GrossCrossings.Directional

/-- The least common cutoff for the ordered pairs, with value zero
when the set of cutoffs is empty. Only large primes are used below. -/
noncomputable def matrixMaximum (p : ℕ) : ℕ := sInf {B : ℕ | WeakCovers p B}

variable {p B D : ℕ}

/-- Any verified cutoff bounds the least one. -/
theorem matrixMaximum_le (h : WeakCovers p B) : matrixMaximum p ≤ B :=
  Nat.sInf_le (s := {b | WeakCovers p b}) h

theorem matrix_cover (hp : p.Prime) (hg : 138240 ≤ p) :
    WeakCovers p (matrixMaximum p) :=
  Nat.sInf_mem (s := {b | WeakCovers p b}) ⟨p/2, weakCovers_half hp hg⟩

theorem matrix_half (hp : p.Prime) (hg : 138240 ≤ p) :
    2 * matrixMaximum p ≤ p := by
  have := matrixMaximum_le (weakCovers_half hp hg)
  omega

/-- A positive least cutoff is attained on a single ordered pair.
There is no finiteness assumption on the collection of matrices. -/
theorem matrix_realizes (hc : WeakCovers p (matrixMaximum p)) (hb : 0 < matrixMaximum p) :
    ∃ M N : Mat, Admissible p M ∧ Admissible p N ∧
      WitnessBridge.Before M N (matrixMaximum p) ∧
      count N (matrixMaximum p) < count M (matrixMaximum p) := by
  have h : ¬ WeakCovers p (matrixMaximum p - 1) := by
    intro h'
    have := matrixMaximum_le h'
    omega
  unfold WeakCovers at h
  push Not at h
  obtain ⟨M,N,hm,hn,hi,ht⟩ := h
  rcases hc M N hm hn with he | ⟨n,hn₀,hn₁,he⟩
  · obtain ⟨Q,hQ⟩ := he
    exact (hi Q hQ).elim
  have prior : WitnessBridge.Before M N (matrixMaximum p) := by
    intro m hm₀ hm₁
    exact ht m hm₀ (by omega)
  have heq : n = (matrixMaximum p : ℤ) := by
    have : ¬ n < (matrixMaximum p : ℤ) := fun hlt => not_lt.mpr (prior n hn₀ hlt) he
    omega
  exact ⟨M,N,hm,hn,prior,heq ▸ he⟩

theorem matrix_centered (hp : p.Prime) (hg : 138240 ≤ p) (hb : 0 < matrixMaximum p) :
    CenteredMaximum p (matrixMaximum p) := by
  obtain ⟨M,N,hm,hn,h,e⟩ := matrix_realizes (matrix_cover hp hg) hb
  exact centered_maximum hp.pos hm hn h e

theorem matrix_refined [hp : Fact p.Prime] (hg : 138240 ≤ p) (hb : 0 < matrixMaximum p) :
    RefinedExtremal p (matrixMaximum p) :=
  (matrix_centered hp.out hg hb).refined (by omega) (saturatedExtension p)
    (short_basis_rigidity hp.out) (matrix_half hp.out hg)

/-- Exact equality on a progression for each admissible auxiliary prime. -/
theorem matrix_progression [hp : Fact p.Prime] (hD : AxisPrime D)
    (hc : SieveClass D p) (hsize : 10*D^3 ≤ p) :
    p < 6*matrixMaximum p ∧ 6*D*matrixMaximum p = (D+25)*p+150 := by
  have hg : 138240 ≤ p := by
    have h := Nat.pow_le_pow_left (show 301 ≤ D from hD.2.1) 3
    omega
  exact progression_value_direct hD hc hsize (matrix_cover hp.out hg)
    (fun h => matrix_refined hg (by omega))

theorem matrix_axis_cluster (hD : AxisPrime D) :
    axisValue D ∈ primeSpectrum (primeRatio matrixMaximum) := by
  apply axis_cluster_direct (N := 138240) _ hD
  intro q hq hpr
  exact ⟨matrix_cover hpr.out hq, fun h => matrix_refined hq (by omega)⟩

/-- The infinite upper spectrum, including its unique accumulation point,
requires no analytic or class-number input. -/
theorem matrix_upper_spectrum :
    liminf (primeRatio matrixMaximum) throughPrimes ≤ 1/6 ∧
    (1/6 : ℝ) ∈ primeSpectrum (primeRatio matrixMaximum) ∧
    (primeSpectrum (primeRatio matrixMaximum) ∩ Set.Ioi (1/6)).Infinite ∧
    (primeSpectrum (primeRatio matrixMaximum) ∩ Set.Ioi (1/6)).Countable ∧
    (∀ t : ℝ, 1/6 < t →
      Set.Finite (primeSpectrum (primeRatio matrixMaximum) ∩ Set.Ici t)) ∧
    (∀ x : ℝ, 1/6 < x → x ∈ primeSpectrum (primeRatio matrixMaximum) → AxisSlope x) ∧
    (∀ x : ℝ, AccPt x (𝓟 (primeSpectrum (primeRatio matrixMaximum) ∩ Set.Ioi (1/6))) ↔
      x = 1/6) := by
  apply shape_direct (N := 138240)
  intro q hq hpr
  exact ⟨matrix_cover hpr.out hq, fun h => matrix_refined hq (by omega)⟩

/-- At an arbitrary large prime a single reduced plane is enough
for the reverse inequality. -/
theorem matrix_sixth (hp : p.Prime) (hg : 138240 ≤ p) (hs : PlaneSupply p) :
    p ≤ 6 * matrixMaximum p :=
  via_plane hp hs ((matrix_cover hp hg).covers hp.pos)

def FullMatrixSpectrum : Prop :=
    liminf (primeRatio matrixMaximum) throughPrimes = 1/6 ∧
    (primeSpectrum (primeRatio matrixMaximum)).Infinite ∧
    (primeSpectrum (primeRatio matrixMaximum)).Countable ∧
    (∀ t : ℝ, 1/6 < t →
      Set.Finite (primeSpectrum (primeRatio matrixMaximum) ∩ Set.Ici t)) ∧
    (∀ x : ℝ, 1/6 < x → x ∈ primeSpectrum (primeRatio matrixMaximum) → AxisSlope x) ∧
    (∀ x : ℝ, AccPt x (𝓟 (primeSpectrum (primeRatio matrixMaximum))) ↔ x = 1/6)

theorem matrix_spectrum (planes : ∀ᶠ p in throughPrimes, PlaneSupply p) :
    FullMatrixSpectrum := by
  have h := eventually_atTop.mp (eventually_inf_principal.mp planes)
  apply shape_of_geometry h
  obtain ⟨P,hP⟩ := h
  refine ⟨max P 138240, ?_⟩
  intro p hp hpr
  have hg : 138240 ≤ p := by omega
  have hl := matrix_sixth hpr.out hg (hP p (by omega) hpr.out)
  exact ⟨(matrix_cover hpr.out hg).covers hpr.out.pos, matrix_refined hg (by omega)⟩

theorem matrix_spectrum_of_class_count {h : ℕ → ℕ}
    (large : ∀ᶠ p in throughPrimes, 15488 ≤ h p)
    (classes : ∀ᶠ p in throughPrimes, ∃ T : Finset (ℤ × ℤ × ℤ),
      h p ≤ 8*T.card ∧ ∀ t ∈ T, Reduced23 p t) :
    FullMatrixSpectrum := by
  apply matrix_spectrum
  filter_upwards [large,classes] with p hp hc
  obtain ⟨T,hs,ht⟩ := hc
  exact planeSupply_of_card ht (by omega)

end GrossCrossings.Directional
