import GrossCrossings.Directional.SignFiberMiddleIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Normalizing the integrated middle error

The factor M incurred in the vertical error is absorbed by exp(-b m log m).
With the same normalization as SignFiberAssembly.Conditional.middle, the
coefficient is at most 10 exp((3e - δ/128)m) for a cutoff a ≤ exp(e m).
It decays whenever 3e < δ/128.
-/

namespace GrossCrossings.Directional.SignFiberMiddleRate

open Real Filter SignFiberMiddleIntegral SignFiberHaarPair SignFiberGrid
  SignFiberClipped SignFiberIntegrate SignFiberVerticalSection
open scoped Interval
noncomputable section

/-- Explicit finite normalization, before specializing the two errors
or the cutoff to exponential functions. V denotes W^j. -/
theorem normalized_cost {u a M V η ε E : ℝ}
    (hM : 0 < M) (hV : 0 ≤ V) (hu : M*u^2 ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ E) (hE : 1 ≤ E)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hε : 0 ≤ ε) (hε' : M*ε ≤ η) :
    cost u a (M*V) η ε ≤ 10 * η * E^3 / M * V := by
  have hE' : 0 ≤ E := by linarith
  have h1 : 4 * η * (M*u^2)^2 * a^3 ≤ 4 * η * 1^2 * E^3 := by gcongr
  have h2 : 3 * (1+η) * (M*ε) * (M*u^2) * a^2 ≤ 3 * (1+1) * η * 1 * E^3 := by
    have ha2 := (pow_le_pow_left₀ ha ha' 2).trans (pow_le_pow_right₀ hE (by decide : 2 ≤ 3))
    gcongr
  have hp : 1 ≤ π := by linarith [pi_gt_three]
  apply (mul_le_mul_iff_right₀ hM).mp
  calc
    _ = V/π * (4 * η * (M*u^2)^2 * a^3 +
        3 * (1+η) * (M*ε) * (M*u^2) * a^2) := by unfold cost; ring
    _ ≤ V * (4 * η * 1^2 * E^3 + 3 * (1+1) * η * 1 * E^3) :=
      mul_le_mul (div_le_self hV hp) (add_le_add h1 h2) (by positivity) hV
    _ = _ := by field_simp; ring

private theorem absorb {b d : ℝ} (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop, ∀ M : ℝ, M ≤ 2^m →
      M * exp (-b*m*log m) ≤ exp (-d*m) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop ((log 2 + d)/b)] with m hm
  have hh := (div_le_iff₀ hb).mp hm
  intro M hM
  refine (mul_le_mul_of_nonneg_right hM (exp_pos _).le).trans ?_
  have he : (2 : ℝ)^m = exp ((m : ℝ)*log 2) := by rw [exp_nat_mul, exp_log (by norm_num)]
  rw [he, ← exp_add, exp_le_exp]
  dsimp only [Function.comp_apply] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

/-- Normalization for a cutoff bounded above by exp(e m), uniformly in W^j. -/
theorem cost_eventually {b d e : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (he : 0 ≤ e) :
    ∀ᶠ m : ℕ in atTop, ∀ (M V u a : ℝ), 0 < M → M ≤ 2^m → 0 ≤ V →
      M*u^2 ≤ 1 → 0 ≤ a → a ≤ exp (e*m) →
      cost u a (M*V) (exp (-d*m)) (exp (-b*m*log m)) ≤
        10 * exp ((3*e-d)*m) / M * V := by
  filter_upwards [absorb (d := d) hb] with m hm
  intro M V u a hM hM' hV hu ha ha'
  have hη : exp (-d*m) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hE := Real.one_le_exp_iff.mpr (show 0 ≤ e*m by positivity)
  refine (normalized_cost hM hV hu ha ha' hE (exp_pos _).le hη (exp_pos _).le (hm _ hM')).trans_eq ?_
  rw [mul_assoc 10, ← exp_nat_mul, ← exp_add]
  push_cast
  ring_nf

universe v w

/-- The middle estimate for the actual conditional integrals, in the
normalization used by the finite assembly. No sum over possible free
patterns or estimate for the omitted tail of K is implicit here. -/
theorem middle_rate {δ b e : ℝ} (hb : 0 < b) (hb' : 2 * b < δ) (he : 0 ≤ e) :
    ∀ᶠ m : ℕ in atTop,
    ∀ (I : Type v) [Fintype I] [DecidableEq I] (N : I → ℕ),
      δ * m ≤ (Fintype.card I : ℝ) → (∀ i, 3 ≤ N i) →
      Pairwise (fun i j => (N i).Coprime (N j)) →
      ∀ (σ : I → Bool) (J : Type w) [Fintype J] [DecidableEq J] (L : J → ℕ),
        δ * m ≤ (Fintype.card J : ℝ) → (∀ i, 2 ≤ L i) →
        Pairwise (fun i j => (L i).Coprime (L j)) →
        ∀ (y : ∀ j, Point (L j)) (t : ℝ → Circle) (c : ℝ → (∀ i, Point (N i)) → Circle),
          Measurable t → (∀ x, Measurable (fun s => c s x)) →
          ∀ (M W x u a : ℝ) (r : ℕ), 0 < M → M ≤ 2^m → 0 ≤ W → x ≤ 2 →
          0 < u → u^2 = x / (π*M) → 0 ≤ a → a ≤ exp (e*m) → u^2*a ≤ 1/2 → 0 < r → r ≤ m →
          let j := Fintype.card J
          |(∫ s in (0 : ℝ)..u*a, 6*s/π * (M*W^j) *
            fractionAverage N σ (t s) L y (c s) (u*s) (s/u) r) -
            (6/π^2 * x^2 * K r a) / M * W^j| ≤
            10 * exp ((3*e-δ/128)*m) / M * W^j := by
  have hd : 0 ≤ δ/128 := by linarith
  filter_upwards [middle_eventually.{v,w} hb.le hb', cost_eventually hb hd he] with m hm hcost
  intro I _ _ N hk hN hcN σ J _ _ L hj hL hcL y t c ht hc M W x u a r hM hM' hW hx hu hu2 ha ha' hh hr hrm
  have hp : M*u^2 ≤ 1 := by
    rw [hu2, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul, mul_comm π M]
    exact mul_le_mul_of_nonneg_left (by linarith [pi_gt_three]) hM.le
  have hi := hm I N hk hN hcN σ J L hj hL hcL y t c ht hc M W x u a r hM hW hu hu2 ha hh hr hrm
  dsimp only at hi ⊢
  rw [show (6/π^2 * x^2 * K r a) / M * W^Fintype.card J =
    6/π^2 * x^2 * (W^Fintype.card J/M) * K r a by ring]
  refine hi.trans ?_
  rw [neg_div]
  exact hcost _ _ _ _ hM hM' (by positivity) hp ha ha'

end
end GrossCrossings.Directional.SignFiberMiddleRate
