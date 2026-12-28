import GrossCrossings.Directional.EndpointLimitBands

/-!
# The two prime endpoint bounds for varying finite counts

The test and its square run over the same finite set of occurrences.
The restricted theorem uses a local condition on each occurrence and
one density statement on the dyadic primes.
-/

namespace GrossCrossings.Directional.EndpointLimit

open Filter Finset Arrival
open scoped Topology
noncomputable section

variable {ι : Type*}

def first (S : ℝ → ℕ → Finset ι) (w : ℝ → ℕ → ι → ℝ) : Count :=
  fun P p => ∑ i ∈ S P p, w P p i

def second (S : ℝ → ℕ → Finset ι) (w : ℝ → ℕ → ι → ℝ) : Count :=
  fun P p => ∑ i ∈ S P p, (w P p i)^2

def Nonnegative (S : ℝ → ℕ → Finset ι) (w : ℝ → ℕ → ι → ℝ) : Prop :=
  ∀ᶠ P in atTop, ∀ p ∈ dyadic P, ∀ i ∈ S P p, 0 ≤ w P p i

/-- (P3) at the actual positive root, for a single sample point. -/
theorem p3 (I : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : a^2 < b) :
    radius a b ^ 2 ≤ ((∑ i ∈ I, w i) - a)^2 + ((∑ i ∈ I, w i ^ 2) - b)^2 :=
  PrimeBump.squared_error I w hw (radius_spec ha hb).1.le (radius_spec ha hb).2.le

/-- (P1) uses the specified main term, without empirical centering. -/
theorem p1 {S : ℝ → ℕ → Finset ι} {w : ℝ → ℕ → ι → ℝ}
    {a b : ℝ} {f g : Signal} (ha : 0 ≤ a) (hb : a^2 < b) (hw : Nonnegative S w)
    (sf : Bands (first S w) (fun _ _ => a) f)
    (sg : Bands (second S w) (fun _ _ => b) g) :
    ((radius a b ^ 2 : ℝ) : EReal) ≤
      liminf (fun P => ((ms (dyadic P) (f P) + ms (dyadic P) (g P) : ℝ) : EReal))
        atTop := by
  have h : ∀ᶠ P in atTop, radius a b ^ 2 ≤ energy (dyadic P)
      (fun p => first S w P p - a) (fun p => second S w P p - b) (0:ℂ).re (0:ℂ).re := by
    filter_upwards [hw, eventually_ge_atTop (8192:ℝ)] with P hP hbig
    rw [energy, le_div_iff₀ (large_sample hbig), mul_comm]
    simpa only [first, second, Complex.zero_re, sub_zero, sum_const, nsmul_eq_mul] using
      sum_le_sum (s := dyadic P) (fun p hp => p3 (S P p) (w P p) (hP p hp) ha hb)
  simpa only [sub_zero] using transfer (fun _ => 0) (fun _ => 0)
    (pow_pos (radius_spec ha hb).1 2) tendsto_const_nhds (p4 sf sg) h

/-- The reduced congruence of any selected block and vector. -/
def LocalRow (p : ℕ) : Prop :=
  ∃ a b u x y : ZMod 3, a = -1 ∧ b = -1 ∧ u ≠ 0 ∧
    2*(p : ZMod 3) + (b*x^2 - 2*u*x*y + a*y^2) = 0

theorem on_two {P : ℝ} (hP : 8192 ≤ P) {p : ℕ} (hp : p ∈ dyadic P)
    (h : LocalRow p) : (p : ZMod 3) = 2 := by
  obtain ⟨hpr, hlt, _⟩ := (mem_dyadic (by linarith : 0 ≤ P)).mp hp
  have hp0 : (p : ZMod 3) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    rcases (Nat.dvd_prime hpr).mp hd with h1 | h3
    · norm_num at h1
    · have h3' : (3 : ℝ) = p := by exact_mod_cast h3
      linarith
  obtain ⟨a, b, u, x, y, rfl, rfl, hu, he⟩ := h
  have hus : u^2 = 1 := (by decide : ∀ z : ZMod 3, z ≠ 0 → z^2 = 1) u hu
  refine (PrimeBump.solvable_mod_three p u hp0 hu).mp ⟨x, y, ?_⟩
  rw [add_sq, mul_pow, hus]
  convert he using 1
  ring

def active (P : ℝ) : Finset ℕ := (dyadic P).filter fun p => (p : ZMod 3) = 2
def inactive (P : ℝ) : Finset ℕ := (dyadic P).filter fun p => (p : ZMod 3) ≠ 2

def share (P : ℝ) : ℝ := (active P).card / ((dyadic P).card : ℝ)

def restricted (a : ℝ) : Count :=
  fun _ p => if (p : ZMod 3) = 2 then 2/13*a else 0

theorem scaled_gap {a b : ℝ} (ha : 0 ≤ a) (hb : a^2 < b) :
    0 ≤ 2/13*a ∧ (2/13*a)^2 < 2/13*b := by
  constructor
  · positivity
  · nlinarith [sq_nonneg a]

/-- A finite-sample bound about every pair of centres. -/
theorem finite_contrast {S : ℝ → ℕ → Finset ι} {w : ℝ → ℕ → ι → ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : a^2 < b) {P : ℝ} (hP : 8192 ≤ P)
    (hw : ∀ p ∈ dyadic P, ∀ i ∈ S P p, 0 ≤ w P p i)
    (hrow : ∀ p ∈ dyadic P, ∀ _i ∈ S P p, LocalRow p) (m n : ℝ) :
    share P * (1-share P) * radius (2/13*a) (2/13*b)^2 ≤ energy (dyadic P)
      (fun p => first S w P p - restricted a P p)
      (fun p => second S w P p - restricted b P p) m n := by
  have hp := large_sample hP
  have hdis : Disjoint (active P) (inactive P) := by
    exact disjoint_left.mpr fun i hi hi' => (mem_filter.mp hi').2 (mem_filter.mp hi).2
  have hc : ((active P).card:ℝ) + (inactive P).card = (dyadic P).card := by
    unfold active inactive
    exact_mod_cast card_filter_add_card_filter_not (s := dyadic P) (fun p : ℕ => (p : ZMod 3) = 2)
  have hm : (inactive P).card / ((dyadic P).card : ℝ) = 1-share P := by
    unfold share
    field_simp
    linarith
  rw [← hm]
  unfold share energy
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (PrimeContrast.contrast _ _ (radius (2/13*a) (2/13*b)) m n
      (filter_subset _ _) (filter_subset _ _) hdis ?_) hp.le)
  · unfold active inactive
    ring
  intro i hi j hj
  obtain ⟨hi, hi2⟩ := mem_filter.mp hi
  obtain ⟨hj, hj2⟩ := mem_filter.mp hj
  have hj0 : S P j = ∅ := eq_empty_iff_forall_notMem.mpr fun k hk =>
    hj2 (on_two hP hj (hrow j hj k hk))
  obtain ⟨ha', hb'⟩ := scaled_gap ha hb
  simpa [first, second, restricted, hi2, hj2, hj0] using
    p3 (S P i) (w P i) (hw i hi) ha' hb'

/-- (P2) with the empirical complex means. The only input about
prime progressions is the density of the class 2 mod 3. -/
theorem p2 {S : ℝ → ℕ → Finset ι} {w : ℝ → ℕ → ι → ℝ}
    {a b : ℝ} {f g : Signal} (ha : 0 ≤ a) (hb : a^2 < b) (hw : Nonnegative S w)
    (hrow : ∀ᶠ P in atTop, ∀ p ∈ dyadic P, ∀ _i ∈ S P p, LocalRow p)
    (hπ : Tendsto share atTop (𝓝 (1/2 : ℝ)))
    (sf : Bands (first S w) (restricted a) f)
    (sg : Bands (second S w) (restricted b) g) :
    ((radius (2/13*a) (2/13*b)^2 / 4 : ℝ) : EReal) ≤
      liminf (fun P => ((variance (dyadic P) (f P) +
        variance (dyadic P) (g P) : ℝ) : EReal)) atTop := by
  let r := radius (2/13*a) (2/13*b)
  have hr : 0 < r := (radius_spec (scaled_gap ha hb).1 (scaled_gap ha hb).2).1
  have hl : Tendsto (fun P => share P * (1-share P) * r^2) atTop (𝓝 (r^2/4)) := by
    have he : (1/2:ℝ)*(1-1/2)*r^2 = r^2/4 := by ring
    rw [← he]
    exact (hπ.mul (tendsto_const_nhds.sub hπ)).mul_const _
  refine transfer (fun P => mean (dyadic P) (f P)) (fun P => mean (dyadic P) (g P))
    (by change 0 < r^2/4; positivity) hl (p4 sf sg) ?_
  filter_upwards [hw, hrow, eventually_ge_atTop (8192:ℝ)] with P hw' hrow' hbig
  exact finite_contrast ha hb hbig hw' hrow' _ _

end
end GrossCrossings.Directional.EndpointLimit
