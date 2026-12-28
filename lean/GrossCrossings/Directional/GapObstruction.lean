import GrossCrossings.Directional.GapForce
import GrossCrossings.Directional.GapPowers

/-! A finite signed subfamily rules out a power saving for a sequence of packets. -/

open Finset Filter
noncomputable section

namespace GrossCrossings.Directional.GapBarrier

/-- A row family at one scale. The type of the tuples need not be constant in size. -/
structure Packets (ι : Type*) where
  B : Finset ι
  F : Finset ι
  G : Finset ℤ
  S : Finset ℤ
  J : ℕ
  z : ι → ℤ → ℂ
  w : ι → ℝ
  sub : F ⊆ B
  cover : ∀ g ∈ G, Ico (g - (J : ℤ)) g ⊆ S
  pos : 0 < J

namespace Packets
variable {ι : Type*} (p : Packets ι)

def D := diag p.B p.G p.z
def V := shifts p.B p.G p.J p.z / (p.J : ℝ)
def M := ∑ b ∈ p.F, p.w b * ∑ g ∈ p.G, (p.z b g).re
def W := ∑ b ∈ p.F, p.w b ^ 2

theorem normalized :
    p.M ^ 2 ≤ p.W * (p.S.card : ℝ) * ((p.D + 2 * p.V) / p.J) := by
  have hp : (0 : ℝ) < p.J := by exact_mod_cast p.pos
  have h := force p.B p.F p.G p.S p.J p.z p.w p.sub p.cover
  rw [mul_pow] at h
  apply (mul_le_mul_iff_right₀ (pow_pos hp 2)).mp
  refine h.trans_eq ?_
  change p.W * ((p.S.card : ℝ) * ((p.J : ℝ) * p.D + 2 * shifts p.B p.G p.J p.z)) = _
  unfold V
  field_simp

/-- The inputs are the actual weighted signed sum, the cost of the subfamily
and the number of starts. No assumption on individual correlations is used. -/
theorem lower {R β η c A K : ℝ} (hR : 0 < R) (hc : 0 < c) (hA : 0 < A) (hK : 0 < K)
    (hm : c * R ^ (5 - 7 * β / 2) ≤ p.M)
    (hw : p.W ≤ A * R ^ (5 - 4 * β + η))
    (hs : (p.S.card : ℝ) ≤ K * R ^ (1 + β)) :
    c ^ 2 / (A * K) * R ^ (4 - 4 * β - η) ≤ (p.D + 2 * p.V) / p.J := by
  have hw0 : 0 ≤ p.W := sum_nonneg fun _ _ => sq_nonneg _
  have hm0 : 0 < c * R ^ (5 - 7 * β / 2) := by positivity
  have hp : 0 < p.M ^ 2 := pow_pos (hm0.trans_le hm) _
  have hn : 0 ≤ (p.D + 2 * p.V) / p.J := by
    by_contra! h
    exact hp.not_ge (p.normalized.trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le))
  apply (mul_le_mul_iff_right₀ (show 0 < A * R ^ (5 - 4 * β + η) *
      (K * R ^ (1 + β)) by positivity)).mp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul hw hs (Nat.cast_nonneg _) (by positivity)) hn)
  refine le_trans ?_ ((pow_le_pow_left₀ hm0.le hm 2).trans p.normalized)
  apply le_of_eq
  rw [mul_pow, ← Real.rpow_mul_natCast hR.le]
  have ex : (5 - 7 * β / 2) * (↑(2 : ℕ) : ℝ) =
      (5 - 4 * β + η) + (1 + β) + (4 - 4 * β - η) := by push_cast; ring
  rw [ex, Real.rpow_add hR (5 - 4 * β + η + (1 + β)) (4 - 4 * β - η),
    Real.rpow_add hR (5 - 4 * β + η) (1 + β)]
  field_simp

theorem no_G {α : Type*} {l : Filter α} [l.NeBot] (y : α → Packets ι)
    {R : α → ℝ} {β ε : ℝ} (hR : Tendsto R l atTop) (hb : 5 / 6 ≤ β) (he : 0 < ε)
    (hJ : ∃ d : ℝ, 0 < d ∧ ∀ᶠ i in l, d * R i ^ (3 * β - 1 + ε) ≤ (y i).J)
    (hD : ∀ η : ℝ, 0 < η → ∃ L : ℝ, 0 ≤ L ∧
      ∀ᶠ i in l, (y i).D ≤ L * R i ^ (8 - 7 * β + η))
    (hm : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, c * R i ^ (5 - 7 * β / 2) ≤ (y i).M)
    (hw : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧
      ∀ᶠ i in l, (y i).W ≤ A * R i ^ (5 - 4 * β + η))
    (hs : ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l, ((y i).S.card : ℝ) ≤ K * R i ^ (1 + β)) :
    ¬ ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ i in l,
      (y i).V ≤ C * (y i).J * R i ^ (9 - 10 * β - δ) := by
  refine GapPowers.no_power_saving hR hb he (fun i => (y i).D)
    (fun i => (y i).J) (fun i => (y i).V) hD hJ ?_
  intro η hη
  obtain ⟨c, hc, hm'⟩ := hm
  obtain ⟨A, hA, hw'⟩ := hw η hη
  obtain ⟨K, hK, hs'⟩ := hs
  refine ⟨c ^ 2 / (A * K), by positivity, Eventually.frequently ?_⟩
  filter_upwards [hR.eventually (eventually_gt_atTop 0), hm', hw', hs']
    with i hr h1 h2 h3
  exact (y i).lower hr hc hA hK h1 h2 h3

end Packets
end GrossCrossings.Directional.GapBarrier
