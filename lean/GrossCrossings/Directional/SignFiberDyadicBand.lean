import GrossCrossings.Directional.SignFiberDyadicLaw
import GrossCrossings.Directional.SignFiberDyadicKernel
import GrossCrossings.Directional.SignFiberDyadicTilt

/-!
# The dyadic boundary on the odd prime grid

The inputs are inequalities for the counted rows and for the contribution
of the remaining strata. They are expressed before evaluating either
chord integral. This file does not assume that the observations already
have the proposed asymptotic.
-/

namespace GrossCrossings.Directional.SignFiberDyadicBand

open Finset Real Filter Topology SignFiberDyadicKernel SignFiberDyadicLaw SignFiberDyadicTilt
noncomputable section

def N (m : ℕ) (i : Fin m) : ℝ := SignFiberPrime.q 1 i.val

def level (m k : ℕ) : ℝ := 6 / π^2 * (b univ (N m) k / (2^(m-1) * 2^k))

def tilted (m r k : ℕ) : ℝ := q univ (N m) (2^(r-1)) k

theorem N_pos (m : ℕ) : ∀ i ∈ univ, 0 < N m i := by
  intro i _
  unfold N
  exact_mod_cast (SignFiberPrime.q_prime 1 i.val).pos

theorem level_pos {m k : ℕ} (hk : k ≤ m) : 0 < level m k := by
  have hb : 0 < b univ (N m) k :=
    q_pos (N_pos m) zero_lt_one (by simpa using hk)
  unfold level
  positivity

theorem level_ratio {m r k : ℕ} (hk : k ≤ m) (hr : 0 < r) :
    level m (k + 1) / level m k * 2^r = tilted m r (k + 1) / tilted m r k := by
  have h := adjacent_dyadic (N_pos m) (by simpa using hk : k ≤ (univ : Finset (Fin m)).card) hr
  unfold level tilted
  have hb : 0 < b univ (N m) k := q_pos (N_pos m) zero_lt_one (by simpa using hk)
  have hq : 0 < q univ (N m) (2^(r-1)) k := q_pos (N_pos m) (by positivity) (by simpa using hk)
  field_simp at h ⊢
  rw [pow_succ (2:ℝ) k]
  linear_combination (2:ℝ)^k / 4 * h

/-- The physical row integral at a displaced gate. `x` is the disk
area in units of 1/M and is fixed within one experiment. -/
def gateMass (m k : ℕ) (u t Z : ℝ) :=
  6 * u ^ 4 / π * diskMass t Z * ((2:ℝ) ^ (m-1) / 2 ^ k) * b univ (N m) k

theorem gateMass_eq {m k : ℕ} {u x t Z : ℝ} (hu : u^2 = x / (π * 2^(m-1)))
    (ht : 0 < t) (ht' : t ≤ 1) (hZ : 2/t ≤ Z) :
    gateMass m k u t Z = x^2 * level m k / t^3 := by
  unfold gateMass level
  rw [diskMass_full ht ht' hZ, show u^4 = (u^2)^2 by ring, hu]
  field_simp

/-- The errors `e` and `d` are absolute probability masses.
Here `c` counts rows on shell k and `p` counts samples on all shells. -/
structure Control (m k : ℕ) (u x t Z h e d c p : ℝ) : Prop where
  radius : u^2 = x / (π * 2^(m-1))
  area : 0 < x
  central : k ≤ m
  band : 1/2 ≤ t ∧ t ≤ 1
  cap : 8 ≤ Z
  tolerance : 0 ≤ h ∧ h ≤ 1/4
  lower : gateMass m k u (min 1 (t+h)) Z - e ≤ c
  upper : c ≤ gateMass m k u (t-h) Z + e
  duplicates : c - d ≤ p
  remainder : p ≤ c + d

theorem Control.tests {m k : ℕ} {u x t Z h e d c p : ℝ}
    (H : Control m k u x t Z h e d c p) :
    let B := x^2 * level m k
    Tests (p/B) (c/B) t h (e/B) (d/B) := by
  have hl := H.lower
  have hu := H.upper
  have hx := H.area
  have hpos := level_pos H.central
  have hb : 0 < x^2 * level m k := by positivity
  have ha : 1/4 ≤ min 1 (t+h) := le_min (by norm_num) (by linarith [H.band.1,H.tolerance.1])
  have hh : 1/4 ≤ t-h := by linarith [H.band.1,H.tolerance.2]
  have hcap : ∀ y : ℝ, 1/4 ≤ y → 2/y ≤ Z := by
    intro y hy
    exact le_trans ((div_le_iff₀ (by linarith : 0 < y)).mpr (by linarith) : 2/y ≤ 8) H.cap
  rw [gateMass_eq H.radius (by linarith) (min_le_left _ _) (hcap _ ha)] at hl
  rw [gateMass_eq H.radius (by linarith) (by linarith [H.band.2,H.tolerance.1]) (hcap _ hh)] at hu
  have scale (y : ℝ) : x^2 * level m k / y^3 / (x^2 * level m k) = 1 / y^3 := by
    rw [div_right_comm, div_self hb.ne']
  constructor
  · simpa only [sub_div, scale] using div_le_div_of_nonneg_right hl hb.le
  · simpa only [add_div, scale] using div_le_div_of_nonneg_right hu hb.le
  · simpa only [sub_div] using div_le_div_of_nonneg_right H.duplicates hb.le
  · simpa only [add_div] using div_le_div_of_nonneg_right H.remainder hb.le

variable {m k r : ℕ → ℕ} {x t p p' : ℕ → ℝ}

/-- All the estimates refer to the same sequence of experiments. -/
def Controlled (m k : ℕ → ℕ) (x t p : ℕ → ℝ) : Prop :=
  ∃ u Z h e d c : ℕ → ℝ,
    (∀ᶠ i in atTop, Control (m i) (k i) (u i) (x i) (t i) (Z i)
      (h i) (e i) (d i) (c i) (p i)) ∧ Tendsto h atTop (𝓝 0) ∧
    Tendsto (fun i => e i / (x i ^ 2 * level (m i) (k i))) atTop (𝓝 0) ∧
    Tendsto (fun i => d i / (x i ^ 2 * level (m i) (k i))) atTop (𝓝 0)

theorem Controlled.limit (H : Controlled m k x t p) :
    Tendsto (fun i => p i / (x i ^ 2 * level (m i) (k i)) * t i ^ 3) atTop (𝓝 1) := by
  obtain ⟨u,Z,h,e,d,c,H,hh,he,hd⟩ := H
  exact tail (H.mono fun _ hi => hi.band) hh he hd
    (c := fun i => c i / (x i ^ 2 * level (m i) (k i))) (H.mono fun _ hi => hi.tests)

/-- `p` and `p'` count Y ≥ 2^k and Y ≥ 2^k + 1 respectively.
The second control is on the *next* shell, with a different scale.
No lower bound independent of m on the conditioning mass is used. -/
theorem boundary (hr : Tendsto r atTop atTop) (hk : Tendsto k atTop atTop)
    (H : Controlled m k x (fun _ => 1) p)
    (H' : Controlled m (fun i => k i + 1) x
      (fun i => ((2:ℝ) ^ k i + 1) / 2^(k i + 1)) p')
    (hq : Tendsto (fun i => tilted (m i) (r i) (k i + 1) / tilted (m i) (r i) (k i))
      atTop (𝓝 1)) :
    Tendsto (fun i => p' i / p i / (8 / 2^r i)) atTop (𝓝 1) ∧
    Tendsto (fun i => (p i - p' i) / p i) atTop (𝓝 1) := by
  have hp := H.limit
  simp only [one_pow, mul_one] at hp
  obtain ⟨_,_,_,_,_,_,hc,_⟩ := H
  have hj := jump hk hp H'.limit (by
    filter_upwards [hc, hr.eventually (eventually_gt_atTop 0)] with i hi hri
    rw [mul_div_mul_left _ _ (pow_ne_zero 2 hi.area.ne')]
    exact level_ratio hi.central hri) hq
  refine ⟨hj, atom hr ?_ hj⟩
  filter_upwards [hp.eventually_ne one_ne_zero] with i hi
  exact fun h => hi (by simp [h])

end
end GrossCrossings.Directional.SignFiberDyadicBand
