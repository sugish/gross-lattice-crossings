import GrossCrossings.Directional.HighSlope
import GrossCrossings.Directional.CoarseHalf

/-!
# The sharp directional bound and the upper limit

For a centered first excess, only eight possible short blocks could
violate the bound with additive constant 121. Their comparison with
the other lattice requires separate isometry arguments. The final
limit argument only uses the upper bound and the examples at 5 mod 23.
There is no assumption on the supply of discriminants.
-/

open Filter Topology
namespace GrossCrossings.Directional

variable {p H d k b W g l t u : ℤ}

/- The only blocks at or above slope 8/23, in the table above 1/4.
Only the block with d = 23 can give equality of slopes. -/
set_option maxRecDepth 4000 in
private theorem eight_table : ∀ z ∈ highBlocks,
    let a := z.1
    let m := z.2.2.2
    2*m ≤ 23*a →
    (m = 3 ∨ m = 4 ∨ m = 7 ∨ m = 8 ∨ (m = 15 ∧ a = 2) ∨ m = 11 ∨
      (m = 20 ∧ a = 2) ∨ (m = 32 ∧ a = 3)) ∨ (m = 23 ∧ a = 2) := by
  decide +kernel

/-- The additive error in the slope comparison is absorbed by the
strict integral gap unless d = 23 and k = 2. In that case the centered
lift itself gives the sharp correction, since its residue is at most 11. -/
theorem eight_block_or_short (a : EntranceData p H d k b W g l t u)
    (hp : 138240 ≤ p) (hd : 0 < d) (hprim : blockPrimitive k b W)
    (hu : 8*p ≤ 23*H) :
    (d = 23 ∧ k = 2 ∧ H ≤ g) ∨ (d = 3 ∨ d = 4 ∨ d = 7 ∨ d = 8 ∨ (d = 15 ∧ k = 2) ∨
      d = 11 ∨ (d = 20 ∧ k = 2) ∨ (d = 32 ∧ k = 3)) := by
  have hpos : 0 < p := by omega
  have h24 := (CoarseHalf.short_bounds hp a.pos a.red a.cross a.det a.first a.second
    a.t_nonneg a.t_le a.u_le a.minimum).1
  have hw : |W| ≤ k := by simpa [abs_of_pos a.pos] using sq_le_sq.mp a.cross
  have ha : HighAxisData p d k b |W| g l t u :=
    ⟨hpos,a.pos,a.red,abs_nonneg W,hw,by rw [sq_abs,a.det],
      a.first,a.second,a.t_nonneg,a.t_le,a.u_le⟩
  have hprim' : blockPrimitive k b |W| := by
    simpa only [blockPrimitive,Int.natAbs_abs] using hprim
  have hh : p < 4*(H-d) := by omega
  obtain ⟨_,_,hd80,hv⟩ := high_axis ha a.witness hh hprim'
  have hs : 2*d ≤ 23*k := by
    by_contra! h
    have hsq : d^2 ≤ 79^2 := by nlinarith only [hd,show d ≤ 79 by omega]
    have hc := mul_le_mul_of_nonneg_left (show 23*k+1 ≤ 2*d by omega) hpos.le
    linarith only [hp,hsq,hc,(ha.strict a.witness hh).2,
      mul_le_mul_of_nonneg_left hu hd.le]
  rcases eight_table _ hv hs with h | ⟨hd23,hk⟩
  · exact Or.inr h
  change d = 23 at hd23
  change k = 2 at hk
  refine Or.inl ⟨hd23,hk,?_⟩
  rcases a.witness with h | h | ⟨h,_⟩ | ⟨h,_⟩ <;> omega

theorem upper_eight_or_short (a : EntranceData p H d k b W g l t u)
    (hp : 138240 ≤ p) (hd : 0 < d) (hprim : blockPrimitive k b W) :
    23*H ≤ 8*p+121 ∨ (d = 3 ∨ d = 4 ∨ d = 7 ∨ d = 8 ∨ (d = 15 ∧ k = 2) ∨
      d = 11 ∨ (d = 20 ∧ k = 2) ∨ (d = 32 ∧ k = 3)) := by
  by_cases hu : 8*p ≤ 23*H
  · rcases eight_block_or_short a hp hd hprim hu with ⟨hd23,hk,hg⟩ | he
    · left
      have ht := a.t_le
      have ht2 : t^2 ≤ 121 := by nlinarith only [a.t_nonneg, show t ≤ 11 by omega]
      have eq := a.first
      rw [hd23,hk] at eq
      omega
    · exact Or.inr he
  exact Or.inl (by omega)

/-- Dirichlet supplies arbitrarily large primes with the largest correction. -/
theorem frequently_eight_correction {B : ℕ → ℕ}
    (lower : ∃ N : ℕ, ∀ p ≥ N, p.Prime → p % 23 = 5 → 8*p+121 ≤ 23*B p) :
    ∃ᶠ p in throughPrimes, 8*p+121 ≤ 23*B p := by
  obtain ⟨N,hl⟩ := lower
  rw [throughPrimes, frequently_inf_principal, frequently_atTop]
  intro n
  obtain ⟨p,hp,hprime,hres⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max n N) (q:=23) (a:=5)
      (by decide) (by decide)
  exact ⟨p,by omega,hprime,hl p (by omega) hprime hres⟩

/-- The integer correction, including its sign, has upper limit 121. -/
theorem limsup_eight_correction {B : ℕ → ℕ}
    (upper : ∃ N : ℕ, ∀ p ≥ N, p.Prime → 23*B p ≤ 8*p+121)
    (lower : ∃ N : ℕ, ∀ p ≥ N, p.Prime → p % 23 = 5 → 8*p+121 ≤ 23*B p) :
    limsup (fun p : ℕ => 23*(B p:ℤ)-8*(p:ℤ)) throughPrimes = 121 := by
  have hl : ∃ᶠ p in throughPrimes, 121 ≤ 23*(B p:ℤ)-8*(p:ℤ) :=
    (frequently_eight_correction lower).mono fun p hp => by omega
  have hu : ∀ᶠ p in throughPrimes, 23*(B p:ℤ)-8*(p:ℤ) ≤ 121 := by
    obtain ⟨N,hN⟩ := upper
    rw [throughPrimes, eventually_inf_principal, eventually_atTop]
    exact ⟨N,fun p hp hprime => by have := hN p hp hprime; omega⟩
  exact le_antisymm (limsup_le_of_le (IsCoboundedUnder.of_frequently_ge hl) hu)
    (le_limsup_of_frequently_le hl (isBoundedUnder_of_eventually_le hu))

/-- Only one progression is needed for the matching lower bound. -/
theorem limsup_eight {B : ℕ → ℕ}
    (upper : ∃ N : ℕ, ∀ p ≥ N, p.Prime → 23*B p ≤ 8*p+121)
    (lower : ∃ N : ℕ, ∀ p ≥ N, p.Prime → p % 23 = 5 → 8*p+121 ≤ 23*B p) :
    limsup (primeRatio B) throughPrimes = 8/23 := by
  have hl : ∃ᶠ p in throughPrimes, (8:ℝ)/23 ≤ primeRatio B p := by
    have hp : ∀ᶠ p in throughPrimes, p.Prime := by
      rw [throughPrimes, eventually_inf_principal]
      exact Eventually.of_forall fun _ h => h
    apply ((frequently_eight_correction lower).and_eventually hp).mono
    rintro p ⟨h,hprime⟩
    rw [primeRatio, div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hprime.pos), mul_comm _ (23:ℝ)]
    exact_mod_cast (show 8*p ≤ 23*B p by omega)
  obtain ⟨N,hN⟩ := upper
  have hu (y : ℝ) (hy : 8/23 < y) : ∀ᶠ p in throughPrimes, primeRatio B p < y := by
    have ht : Tendsto (fun p : ℕ => (121:ℝ)/(23*p)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
    obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (sub_pos.mpr hy)))
    rw [throughPrimes, eventually_inf_principal, eventually_atTop]
    refine ⟨max N M, ?_⟩
    intro p hp hprime
    have hp' : (0:ℝ) < p := Nat.cast_pos.mpr (show p.Prime from hprime).pos
    have h₁ : (23:ℝ)*B p ≤ 8*p+121 := by exact_mod_cast hN p (by omega) hprime
    have h₂ : (121:ℝ) < (y-8/23)*(23*p) :=
      (div_lt_iff₀ (by positivity)).mp (hM p (by omega))
    rw [primeRatio, div_lt_iff₀ hp']
    linarith only [h₁,h₂]
  have bounded := isBoundedUnder_of_eventually_le
    ((hu 1 (by norm_num)).mono fun _ h => h.le)
  exact le_antisymm
    ((limsup_le_iff (IsCoboundedUnder.of_frequently_ge hl) bounded).mpr hu)
    (le_limsup_of_frequently_le hl bounded)

end GrossCrossings.Directional
