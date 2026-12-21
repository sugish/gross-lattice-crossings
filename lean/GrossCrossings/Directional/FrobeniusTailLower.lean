import GrossCrossings.Directional.FrobeniusWitness

/-!
# Lower bound via the distribution of gcds

The multiplicative bands in `FrobeniusWitness` apply at one common
threshold per band. The supremum allows a different threshold in each
band. We use a finite iteration because all the divisors are at most
the fixed last generator.
-/

open Finset
open GrossCrossings.Directional.FrobeniusWitness

namespace GrossCrossings.Directional.FrobeniusTailLower

variable {ι : Type*} [Fintype ι] {q r : ℕ}

private noncomputable def loss (r m : ℕ) : ℝ :=
  (3 * stepScale r) ^ m * (49 * 8 ^ (r + 1) * (3 * 2 ^ (r + 1)))

private theorem loss_pos (hr : 2 ≤ r) (m : ℕ) : 0 < loss r m := by
  have := stepScale_pos hr
  unfold loss
  positivity

/-- One band of the distribution. The right endpoint is excluded. -/
private theorem band_step (hr : r = Fintype.card ι + 1) (hr₂ : 2 ≤ r) (hq : 0 < q)
    {u : ℝ} (hu : 3 * stepScale r ≤ u) :
    u ^ Fintype.card ι * (gcdTail q u - gcdTail q (4 / 3 * u)) ≤
      loss r (Fintype.card ι) * C (Option (Option ι)) q := by
  let K := (divTail q u).filter fun k : ℕ => Real.log k < 4 / 3 * u
  have hu₀ : 0 < u := by linarith [stepScale_pos hr₂]
  have huv : u ≤ 4 / 3 * u := by linarith
  have hK (k : ℕ) (hk : k ∈ K) :
      k ∣ q ∧ Real.exp (2 * u / 3) ^ 3 ≤ (k : ℝ) ^ 2 ∧ (k : ℝ) ≤ Real.exp (2 * u / 3) ^ 2 := by
    obtain ⟨ht, hhi⟩ := mem_filter.mp hk
    obtain ⟨hd, hlo⟩ := mem_filter.mp ht
    have hk₀ := Nat.pos_of_mem_divisors hd
    refine ⟨Nat.dvd_of_mem_divisors hd, ?_, ?_⟩
    · rw [← Real.log_le_log_iff (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_exp]
      norm_num
      linarith
    · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_exp]
      norm_num
      linarith
  obtain ⟨t, ht, ht', hw, hw'⟩ := choose_scale hr₂ hu
  have hm := band_le_C hr hr₂ ht hq hw hw' K hK
  let p := ∑ k ∈ K, ((q / k).totient : ℝ) / q
  have hp : 0 ≤ p := sum_nonneg fun i _ => by positivity
  have hdiff : gcdTail q u - gcdTail q (4 / 3 * u) = p := by
    rw [gcdTail_split hq huv, add_sub_cancel_right]
  rw [hdiff]
  calc
    _ ≤ (3 * stepScale r * t) ^ Fintype.card ι * p :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu₀.le ht' _) hp
    _ = loss r (Fintype.card ι) *
        ((t : ℝ) ^ Fintype.card ι / (49 * 8 ^ (r + 1)) / (3 * 2 ^ (r + 1)) * p) := by
      unfold loss
      rw [mul_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (loss_pos hr₂ _).le

/-! ## Summing the finite geometric series of bands -/

private theorem iterate_tail (hr : r = Fintype.card ι + 1) (hr₂ : 2 ≤ r) (hq : 0 < q)
    (j : ℕ) {u : ℝ} (hu : 3 * stepScale r ≤ u) (hcut : Real.log q < (4 / 3) ^ j * u) :
    u ^ Fintype.card ι * gcdTail q u ≤
      4 * loss r (Fintype.card ι) * C (Option (Option ι)) q := by
  induction j generalizing u with
  | zero =>
    rw [pow_zero, one_mul] at hcut
    rw [gcdTail_zero hq hcut, mul_zero]
    have := one_le_C (Option (Option ι)) hq
    have := loss_pos hr₂ (Fintype.card ι)
    positivity
  | succ j ih =>
    have hu₀ : 0 < u := by linarith [stepScale_pos hr₂]
    have hv : 3 * stepScale r ≤ 4 / 3 * u := by linarith
    rw [pow_succ, mul_assoc] at hcut
    have hind := ih hv hcut
    have hpow : (4 / 3 : ℝ) ≤ (4 / 3 : ℝ) ^ Fintype.card ι := by
      simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 / 3 by norm_num)
        (show 1 ≤ Fintype.card ι by omega)
    have hmul := mul_le_mul_of_nonneg_right hpow
      (mul_nonneg (pow_nonneg hu₀.le (Fintype.card ι)) (gcdTail_nonneg q (4 / 3 * u)))
    rw [mul_pow] at hind
    have hstep := band_step hr hr₂ hq hu
    linarith

/-- Explicit constants independent of the modulus. The exponent `m` is `n-2`. -/
noncomputable def lowerFactor (m : ℕ) : ℝ :=
  2 + (3 * stepScale (m + 1)) ^ m + 4 * loss (m + 1) m

theorem lowerFactor_pos (m : ℕ) : 0 < lowerFactor m := by
  cases m with
  | zero => norm_num [lowerFactor, loss]
  | succ m =>
    have hr : 2 ≤ m.succ + 1 := by omega
    have := stepScale_pos hr
    have := loss_pos hr m.succ
    unfold lowerFactor
    positivity

private theorem pointwise_nonempty (hr : r = Fintype.card ι + 1) (hr₂ : 2 ≤ r) (hq : 0 < q)
    {u : ℝ} (hu : 1 ≤ u) :
    1 + u ^ Fintype.card ι * gcdTail q u ≤
      lowerFactor (Fintype.card ι) * C (Option (Option ι)) q := by
  have hC := one_le_C (Option (Option ι)) hq
  have hC₀ : 0 ≤ C (Option (Option ι)) q := by linarith
  have h₁ := stepScale_pos hr₂
  have h₂ := loss_pos hr₂ (Fintype.card ι)
  have h₃ := pow_nonneg (by linarith : 0 ≤ 3 * stepScale r) (Fintype.card ι)
  unfold lowerFactor
  rw [← hr]
  by_cases hsmall : u ≤ 3 * stepScale r
  · have hu' : 0 ≤ u := by linarith
    have hh := mul_le_mul (pow_le_pow_left₀ hu' hsmall (Fintype.card ι))
      (gcdTail_le_one hq u) (gcdTail_nonneg q u) h₃
    have hhl := mul_le_mul_of_nonneg_left hC h₃
    linarith [mul_nonneg h₂.le hC₀]
  · obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (Real.log q) (by norm_num : (1 : ℝ) < 4 / 3)
    have hcut : Real.log q < (4 / 3) ^ j * u := hj.trans_le
      (le_mul_of_one_le_right (by positivity) hu)
    have hh := iterate_tail hr hr₂ hq j (not_le.mp hsmall).le hcut
    linarith [mul_nonneg h₃ hC₀]

/-- The pointwise bound also includes the three-generator case `m=0`. -/
theorem gcdTail_le_C (ι : Type*) [Fintype ι] (hq : 0 < q) {u : ℝ} (hu : 1 ≤ u) :
    1 + u ^ Fintype.card ι * gcdTail q u ≤
      lowerFactor (Fintype.card ι) * C (Option (Option ι)) q := by
  by_cases hz : Fintype.card ι = 0
  · have hC := one_le_C (Option (Option ι)) hq
    rw [hz]
    norm_num [lowerFactor, loss]
    linarith [gcdTail_le_one hq u]
  exact pointwise_nonempty (r := Fintype.card ι + 1) rfl (by omega) hq hu

/-- Arithmetic statistic with a supremum over *all* real thresholds at least one. -/
noncomputable def gcdWeak (m q : ℕ) : ℝ :=
  sSup ((fun u : ℝ => u ^ m * gcdTail q u) '' Set.Ici 1)

/-- The lower half of the fixed-modulus comparison, with fully explicit constants.
The sample has `m+2` ordered entries besides `q`, where `m = card ι`. -/
theorem lower_comparison (ι : Type*) [Fintype ι] (hq : 0 < q) :
    1 + gcdWeak (Fintype.card ι) q ≤
      lowerFactor (Fintype.card ι) * C (Option (Option ι)) q := by
  rw [add_comm, ← le_sub_iff_add_le]
  apply csSup_le (Set.nonempty_Ici.image _)
  rintro _ ⟨u, hu, rfl⟩
  exact le_sub_iff_add_le.mpr (by rw [add_comm]; exact gcdTail_le_C ι hq hu)


/-! ## Reindexing and the formula for `n` free entries -/

variable {κ : Type*} [Fintype κ]

theorem rep_equiv (e : ι ≃ κ) (a : κ → ℕ) (q m : ℕ) :
    Rep (a ∘ e) q m ↔ Rep a q m := by
  constructor
  · rintro ⟨x, t, hx, ht, he⟩
    refine ⟨x ∘ e.symm, t, fun j => hx _, ht, ?_⟩
    rw [← e.sum_comp (fun j => a j * (x ∘ e.symm) j)]
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using he
  · rintro ⟨x, t, hx, ht, he⟩
    exact ⟨x ∘ e, t, fun i => hx _, ht, by
      simpa only [Function.comp_apply] using
        ((congrArg (· + q * t) (e.sum_comp (fun j => a j * x j))).trans he)⟩

theorem Z_equiv (e : ι ≃ κ) (a : κ → ℕ) (q : ℕ) :
    Z (a ∘ e) q = Z a q := by
  have hf : f (a ∘ e) q = f a q := by simp only [f, rep_equiv]
  unfold Z
  rw [hf, Fintype.card_congr e]
  simp only [Function.comp_apply, e.prod_comp (fun j => (a j : ℝ))]

theorem sample_equiv (e : ι ≃ κ) (a : κ → ℕ) (q : ℕ) :
    a ∘ e ∈ sample ι q ↔ a ∈ sample κ q := by
  rw [mem_sample, mem_sample]
  have hp : Primitive (a ∘ e) q ↔ Primitive a q := by
    constructor
    · exact fun h d hd hv => h d hd (fun i => hv (e i))
    · exact fun h d hd hv => h d hd ((e.forall_congr_right (q := fun j => d ∣ a j)).mp hv)
  exact and_congr (e.forall_congr_right (q := fun j => 0 < a j ∧ a j ≤ q)) hp

theorem C_equiv (e : ι ≃ κ) (q : ℕ) : C ι q = C κ q := by
  have hs : (sample ι q).card = (sample κ q).card :=
    (card_equiv (e.symm.arrowCongr (Equiv.refl ℕ)) (fun a => (sample_equiv e a q).symm)).symm
  have ht (R : ℝ) : (tail ι q R).card = (tail κ q R).card := by
    symm
    apply card_equiv (e.symm.arrowCongr (Equiv.refl ℕ))
    intro a
    change a ∈ tail κ q R ↔ a ∘ e ∈ tail ι q R
    rw [tail, tail, mem_filter, mem_filter, sample_equiv, Z_equiv]
  have hw : weak ι q = weak κ q := by
    funext R
    rw [weak, weak, hs, ht, Fintype.card_congr e]
  rw [C, C, hw]

theorem lower_all (hn : 2 ≤ Fintype.card ι) (hq : 0 < q) :
    1 + gcdWeak (Fintype.card ι - 2) q ≤ lowerFactor (Fintype.card ι - 2) * C ι q := by
  let m := Fintype.card ι - 2
  have hc : Fintype.card (Option (Option (Fin m))) = Fintype.card ι := by
    rw [Fintype.card_option, Fintype.card_option, Fintype.card_fin]
    unfold m
    omega
  have hh := lower_comparison (Fin m) hq
  rw [Fintype.card_fin, C_equiv (Fintype.equivOfCardEq hc)] at hh
  exact hh

/-- The lower comparison for the original model on ordered tuples of length `n+1`. -/
theorem lower_fin {n : ℕ} (hn : 2 ≤ n) (hq : 0 < q) :
    1 + gcdWeak (n - 2) q ≤ lowerFactor (n - 2) * C (Fin n) q := by
  simpa only [Fintype.card_fin] using
    lower_all (ι := Fin n) (by rwa [Fintype.card_fin]) hq

theorem gcdWeak_bounded (m : ℕ) (hq : 0 < q) :
    BddAbove ((fun u : ℝ => u ^ m * gcdTail q u) '' Set.Ici 1) := by
  refine ⟨lowerFactor m * C (Option (Option (Fin m))) q, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have h := gcdTail_le_C (Fin m) hq hu
  rw [Fintype.card_fin] at h
  linarith

theorem le_gcdWeak (m : ℕ) (hq : 0 < q) {u : ℝ} (hu : 1 ≤ u) :
    u ^ m * gcdTail q u ≤ gcdWeak m q :=
  le_csSup (gcdWeak_bounded m hq) ⟨u, hu, rfl⟩

theorem gcdWeak_nonneg (m : ℕ) (hq : 0 < q) : 0 ≤ gcdWeak m q :=
  (mul_nonneg (pow_nonneg zero_le_one m) (gcdTail_nonneg q 1)).trans
    (le_gcdWeak m hq le_rfl)


end GrossCrossings.Directional.FrobeniusTailLower
