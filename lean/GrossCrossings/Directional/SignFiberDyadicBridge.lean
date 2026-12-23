import GrossCrossings.Directional.SignFiberDyadicBand
import GrossCrossings.Directional.SignFiberDyadicLocal

/-!
# From the subset tilt to the central ratio

The subset law used in the prime grid is exactly the Bernoulli convolution
in `SignFiberDyadicLocal`. Thus two remote blocks of positive mass supply the
adjacent ratio in the dyadic jump theorem, with no pointwise Gaussian input.
-/

namespace GrossCrossings.Directional.SignFiberDyadicBridge

open Finset Filter SignFiberTilt SignFiberDyadicTilt SignFiberDyadicBand
open scoped Topology

variable {ι : Type*} [DecidableEq ι]

/-- Split the subsets according to whether the new coordinate is present. -/
theorem law_insert {i : ι} {I : Finset ι} (hi : i ∉ I) (p : ι → ℝ) :
    law (insert i I) p = SignFiberDyadicLocal.step (p i) (law I p) := by
  funext k
  have h : law (insert i I) p k =
      ∑ J ∈ I.powerset, ((1-p i) * (if J.card = k then mass I p J else 0) +
        p i * (if J.card + 1 = k then mass I p J else 0)) := by
    rw [law, sum_filter, sum_powerset_insert hi, ← sum_add_distrib]
    apply sum_congr rfl
    intro J hJ
    have hij : i ∉ J := fun h => hi (mem_powerset.mp hJ h)
    have he : mass I p (insert i J) = mass I p J := by
      refine prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := by
        rintro rfl
        contradiction
      simp [hji]
    have hm : mass (insert i I) p (insert i J) = p i * mass I p J := by
      rw [← he]
      simp only [mass, prod_insert hi, if_pos (mem_insert_self i J)]
    have hm' : mass (insert i I) p J = (1-p i) * mass I p J := by
      simp only [mass, prod_insert hi, if_neg hij]
    rw [hm, hm', card_insert_of_notMem hij]
    simp only [mul_ite, mul_zero]
  rw [h, sum_add_distrib, ← mul_sum, ← mul_sum]
  cases k <;> simp [SignFiberDyadicLocal.step, law, sum_filter]

theorem law_list (p : ι → ℝ) {l : List ι} (hl : l.Nodup) :
    law l.toFinset p = SignFiberDyadicLocal.law (l.map p) := by
  induction l with
  | nil =>
    funext k
    rw [List.toFinset_nil, law, sum_filter, powerset_empty, sum_singleton]
    simp [mass, SignFiberDyadicLocal.law, eq_comm]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons, law_insert (by simpa using hi), ih hl,
      List.map_cons, SignFiberDyadicLocal.law]

theorem law_eq (I : Finset ι) (p : ι → ℝ) :
    law I p = SignFiberDyadicLocal.law (I.toList.map p) := by
  simpa using law_list p I.nodup_toList

theorem q_props {I : Finset ι} {N : ι → ℝ} {w : ℝ} (hN : ∀ i ∈ I, 0 ≤ N i)
    (hw : 0 < w) :
    (∀ j, 0 ≤ q I N w j) ∧ SignFiberDyadicLocal.Ordered (q I N w) ∧
      SignFiberDyadicLocal.BoundedMass (q I N w) := by
  rw [q, law_eq]
  apply SignFiberDyadicLocal.law_props
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact prob_bounds (hN i (mem_toList.mp hi)) hw

open SignFiberDyadicLocal

theorem q_bounds {I : Finset ι} {N : ι → ℝ} {w c : ℝ} {k n : ℕ}
    (hN : ∀ i ∈ I, 0 ≤ N i) (hw : 0 < w) (hc : 0 < c)
    (hb : Blocks (q I N w) k n c) :
    c ≤ (n : ℝ) * q I N w k ∧
      (∀ j, (n : ℝ) * (q I N w j * c) ≤ 1) ∧
      |q I N w (k+1) / q I N w k - 1| ≤ 1 / ((n : ℝ) * c^2) := by
  obtain ⟨hq, ho, hm⟩ := q_props hN hw
  exact ⟨central_lower hq ho hb, global_upper hq ho hm hb, adjacent_ratio hq ho hm hb hc⟩

variable {m k r n : ℕ → ℕ} {c : ℝ}

theorem tilted_ratio (hc : 0 < c) (hn : Tendsto n atTop atTop)
    (hb : ∀ᶠ i in atTop, Blocks (tilted (m i) (r i)) (k i) (n i) c) :
    Tendsto (fun i => tilted (m i) (r i) (k i + 1) / tilted (m i) (r i) (k i))
      atTop (𝓝 1) := by
  apply ratio_tendsto (Q := fun i => tilted (m i) (r i)) (K := k) hc hn
  filter_upwards [hb] with i hi
  obtain ⟨hq, ho, hm⟩ := q_props (I := univ) (N := N (m i)) (w := (2:ℝ)^(r i-1))
    (fun j hj => (N_pos _ j hj).le) (by positivity)
  exact ⟨hq, ho, hm, hi⟩

/-- Replace the ratio input in the jump theorem by the two block masses. -/
theorem boundary_of_blocks {x p p' : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (hk : Tendsto k atTop atTop)
    (H : Controlled m k x (fun _ => 1) p)
    (H' : Controlled m (fun i => k i + 1) x
      (fun i => ((2:ℝ) ^ k i + 1) / 2^(k i + 1)) p')
    (hc : 0 < c) (hn : Tendsto n atTop atTop)
    (hb : ∀ᶠ i in atTop, Blocks (tilted (m i) (r i)) (k i) (n i) c) :
    Tendsto (fun i => p' i / p i / (8 / 2^r i)) atTop (𝓝 1) ∧
    Tendsto (fun i => (p i - p' i) / p i) atTop (𝓝 1) :=
  SignFiberDyadicBand.boundary hr hk H H' (tilted_ratio hc hn hb)

end GrossCrossings.Directional.SignFiberDyadicBridge
