import GrossCrossings.Directional.FullDFT
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Finite differences for the full linear packet

All sums use one finite set containing the supports of the differences.
A translation is permitted even when the set itself is not invariant.
-/

namespace GrossCrossings.Directional.FullDFT

open Finset ZMod

variable {D : ℕ} [NeZero D] {V : Type*} [AddCommGroup V]

private theorem translate_sum (S : Finset V) (f : V → ℂ) (a : V)
    (hf : ∀ v ∉ S, f v = 0) (ha : ∀ v ∉ S, f (v+a) = 0) :
    (∑ v ∈ S, f (v+a)) = ∑ v ∈ S, f v := by
  have h : (∑' v : V, f (v+a)) = ∑' v : V, f v := (Equiv.addRight a).tsum_eq f
  rwa [tsum_eq_sum ha, tsum_eq_sum hf] at h

omit [AddCommGroup V] in
theorem packet_sub (S : Finset V) (s : V → ZMod D) (w z : V → ℂ) (r : ZMod D) :
    packet S s (w-z) r = packet S s w r - packet S s z r := by
  simp only [packet,Pi.sub_apply,sub_mul,sum_sub_distrib,mul_sub]

theorem packet_shift (S : Finset V) (s : V → ZMod D) (w : V → ℂ) (a : V)
    (hs : ∀ v, s (v+a) = s v + s a)
    (hw : ∀ v ∉ S, w v = 0) (ha : ∀ v ∉ S, w (v+a) = 0) (r : ZMod D) :
    packet S s (fun v => w (v+a)) r = stdAddChar (r*s a) * packet S s w r := by
  let f (v : V) := w v * stdAddChar (-(r*s v))
  have h := translate_sum S f a (fun v hv => by simp [f,hw v hv])
    (fun v hv => by simp [f,ha v hv])
  change _ = stdAddChar (r*s a) * ((D : ℂ)⁻¹ * ∑ v ∈ S, f v)
  rw [← h, mul_left_comm, packet, mul_sum (a := stdAddChar (r*s a))]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  change w (v+a) * stdAddChar (-(r*s v)) =
    stdAddChar (r*s a) * (w (v+a) * stdAddChar (-(r * s (v+a))))
  rw [mul_left_comm (stdAddChar (r*s a)), ← AddChar.map_add_eq_mul, hs,
    show r*s a + -(r*(s v+s a)) = -(r*s v) by ring]

/-- The usual summation-by-parts identity, with all boundary terms zero
by the support hypotheses. -/
theorem packet_difference (S : Finset V) (s : V → ZMod D) (w : V → ℂ)
    (a : V) (hs : ∀ v, s (v+a) = s v + s a) (r : ZMod D) (N : ℕ)
    (hw : ∀ k ≤ N, ∀ v ∉ S, ((fwdDiff a)^[k] w) v = 0) :
    packet S s ((fwdDiff a)^[N] w) r =
      (stdAddChar (r*s a) - 1)^N * packet S s w r := by
  induction N with
  | zero => simp
  | succ n ih =>
    let z := (fwdDiff a)^[n] w
    have hz : ∀ v ∉ S, z v = 0 := hw n (Nat.le_succ _)
    have hza : ∀ v ∉ S, z (v+a) = 0 := by
      intro v hv
      have h := hw (n+1) le_rfl v hv
      rw [Function.iterate_succ_apply'] at h
      change z (v+a) - z v = 0 at h
      rwa [hz v hv,sub_zero] at h
    have hi : packet S s z r =
        (stdAddChar (r*s a) - 1)^n * packet S s w r :=
      ih (fun k hk => hw k (hk.trans (Nat.le_succ _)))
    rw [Function.iterate_succ_apply']
    change packet S s ((fun v => z (v+a)) - z) r = _
    rw [packet_sub, packet_shift S s z a hs hz hza, hi, pow_succ]
    ring

omit [AddCommGroup V] in
theorem packet_norm_le (S : Finset V) (s : V → ZMod D) (w : V → ℂ) (r : ZMod D) :
    ‖packet S s w r‖ ≤ (D : ℝ)⁻¹ * ∑ v ∈ S, ‖w v‖ := by
  rw [packet, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le S _).trans
  simp only [norm_mul,char_norm,mul_one,le_refl]

/-- The right side involves only differences of the original weights. -/
theorem packet_difference_bound (S : Finset V) (s : V → ZMod D) (w : V → ℂ)
    (a : V) (hs : ∀ v, s (v+a) = s v + s a) (r : ZMod D) (N : ℕ)
    (hw : ∀ k ≤ N, ∀ v ∉ S, ((fwdDiff a)^[k] w) v = 0) :
    ‖stdAddChar (r*s a) - 1‖^N * ‖packet S s w r‖ ≤
      (D : ℝ)⁻¹ * ∑ v ∈ S, ‖((fwdDiff a)^[N] w) v‖ := by
  rw [← norm_pow, ← norm_mul, ← packet_difference S s w a hs r N hw]
  exact packet_norm_le _ _ _ _

end GrossCrossings.Directional.FullDFT
