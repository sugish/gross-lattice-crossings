import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower witnesses for the Frobenius tail at a fixed last coordinate

The coefficients are indexed, so repeated entries stay distinct. All
multiplicities, including that of the last coordinate, must be positive.
This makes the last gap meaningful even when a generator is one.
-/

open Finset

namespace GrossCrossings.Directional.FrobeniusWitness

variable {ι : Type*} [Fintype ι]

/-- Positive representation using the entries of `a` and one further generator `q`. -/
def Rep (a : ι → ℕ) (q m : ℕ) : Prop :=
  ∃ x : ι → ℕ, ∃ t : ℕ, (∀ i, 0 < x i) ∧ 0 < t ∧ (∑ i, a i * x i) + q * t = m

/-- No common divisor of the entries and the last generator other than one. -/
def Primitive (a : ι → ℕ) (q : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ q → (∀ i, d ∣ a i) → d = 1

/-- Largest integer without a positive representation, for primitive inputs with `q > 0`. -/
noncomputable def f (a : ι → ℕ) (q : ℕ) : ℕ :=
  sSup {m | ¬ Rep a q m}

variable {a : ι → ℕ} {q m : ℕ}

/-- A nonnegative combination of the generators retains its indexed coefficients. -/
private theorem coeffs (hm : m ∈ AddSubmonoid.closure (insert q (Set.range a))) :
    ∃ x : ι → ℕ, ∃ t : ℕ, (∑ i, a i * x i) + q * t = m := by
  classical
  induction hm using AddSubmonoid.closure_induction with
  | mem m hm =>
    rcases hm with rfl | ⟨j, rfl⟩
    · exact ⟨fun _ => 0, 1, by simp⟩
    · exact ⟨fun i => if i = j then 1 else 0, 0, by simp [mul_ite]⟩
  | zero => exact ⟨fun _ => 0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, b, rfl⟩ := hx
    obtain ⟨v, c, rfl⟩ := hy
    exact ⟨fun i => u i + v i, b + c, by simp only [mul_add, sum_add_distrib]; omega⟩

/-- Subtracting the mandatory copy of each generator gives the usual monoid. -/
theorem rep_shift (a : ι → ℕ) (q m : ℕ) :
    Rep a q (m + ((∑ i, a i) + q)) ↔
      m ∈ AddSubmonoid.closure (insert q (Set.range a)) := by
  constructor
  · rintro ⟨x, t, hx, ht, he⟩
    have h : (∑ i, a i * (x i - 1)) + q * (t - 1) = m := by
      apply Nat.add_right_cancel (m := (∑ i, a i) + q)
      rw [add_add_add_comm, ← sum_add_distrib]
      have hi : ∀ i, a i * (x i - 1) + a i = a i * x i := by
        intro i
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ x i from hx i)]
      simp_rw [hi]
      rw [← Nat.mul_succ q, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ t from ht), he]
    rw [← h]
    apply AddSubmonoid.add_mem
    · apply AddSubmonoid.sum_mem
      intro i _
      rw [mul_comm, ← smul_eq_mul]
      apply AddSubmonoid.nsmul_mem
      apply AddSubmonoid.subset_closure
      exact Or.inr ⟨i, rfl⟩
    · rw [mul_comm, ← smul_eq_mul]
      apply AddSubmonoid.nsmul_mem
      apply AddSubmonoid.subset_closure
      exact Or.inl rfl
  · intro hm
    obtain ⟨x, t, rfl⟩ := coeffs hm
    exact ⟨fun i => x i + 1, t + 1, fun _ => Nat.succ_pos _, Nat.succ_pos _,
      by simp only [mul_add, mul_one, sum_add_distrib]; omega⟩

omit [Fintype ι] in
theorem Primitive.setGcd_eq_one (hp : Primitive a q) :
    Nat.setGcd (insert q (Set.range a)) = 1 :=
  hp _ (Nat.setGcd_dvd_of_mem (Or.inl rfl))
    (fun i => Nat.setGcd_dvd_of_mem (Or.inr ⟨i, rfl⟩))

theorem Primitive.bounded (hp : Primitive a q) :
    BddAbove {m | ¬ Rep a q m} := by
  obtain ⟨N, h⟩ := Nat.exists_mem_closure_of_ge (insert q (Set.range a))
  let s := (∑ i, a i) + q
  refine ⟨N + s, ?_⟩
  intro m hm
  by_contra! hgt
  have hsub : N ≤ m - s := by omega
  have ha := (rep_shift a q (m - s)).mpr (h _ hsub (by rw [hp.setGcd_eq_one]; exact one_dvd _))
  change Rep a q (m - s + s) at ha
  rw [Nat.sub_add_cancel (by omega : s ≤ m)] at ha
  exact hm ha

theorem gap_le (hp : Primitive a q) (hm : ¬Rep a q m) : m ≤ f a q :=
  le_csSup hp.bounded hm

theorem rep_of_lt (hp : Primitive a q) (hm : f a q < m) : Rep a q m := by
  by_contra h
  exact hm.not_ge (gap_le hp h)

theorem last_gap (hp : Primitive a q) (hq : 0 < q) : ¬ Rep a q (f a q) := by
  have hzero : ¬ Rep a q 0 := by
    rintro ⟨x, t, _, ht, he⟩
    have : 0 < q * t := Nat.mul_pos hq ht
    omega
  exact Nat.sSup_mem (s := {m | ¬ Rep a q m}) ⟨0, hzero⟩ hp.bounded

/-! ## A disjoint family of primitive tuples -/

variable {k v z : ℕ} {x : ι → ℕ}

/-- The first block is divisible by `v`. The entry at `none` is the special generator `z`. -/
def block (v : ℕ) (x : ι → ℕ) (z : ℕ) : Option ι → ℕ
  | none => z
  | some i => v * x i

theorem primitive_iff : Primitive x k ↔ Nat.gcd k (univ.gcd x) = 1 := by
  constructor
  · intro h
    exact h _ (Nat.gcd_dvd_left ..)
      (fun i => (Nat.gcd_dvd_right ..).trans (gcd_dvd (mem_univ i)))
  · intro h d hd hv
    have he : d ∣ Nat.gcd k (univ.gcd x) := Nat.dvd_gcd hd (dvd_gcd (fun i _ => hv i))
    rw [h] at he
    exact Nat.eq_one_of_dvd_one he

/-- Recover `v` just from the first block and the last generator `q`. -/
theorem recover_scale (hq : q = v * k) (hx : Primitive x k) :
    Nat.gcd q (univ.gcd fun i => v * x i) = v := by
  rw [hq, Finset.gcd_mul_left, normalize_eq, Nat.gcd_mul_left, primitive_iff.mp hx, mul_one]

theorem primitive_block (hq : q = v * k) (hx : Primitive x k) (hz : Nat.Coprime z v) :
    Primitive (block v x z) q := by
  intro d hd ha
  have dh : d ∣ v := by
    rw [← recover_scale hq hx]
    exact Nat.dvd_gcd hd (dvd_gcd fun i _ => ha (some i))
  exact Nat.eq_one_of_dvd_one (hz.gcd_eq_one ▸ Nat.dvd_gcd (ha none) dh)

/-- Even allowing repeated entries, the ordered tuple uniquely determines all parameters.
In particular the images belonging to different divisors `k` are disjoint. -/
theorem block_unique {v' k' z' : ℕ} {x' : ι → ℕ}
    (hq : 0 < q) (hk : q = v * k) (hk' : q = v' * k')
    (hx : Primitive x k) (hx' : Primitive x' k')
    (h : block v x z = block v' x' z') :
    v = v' ∧ k = k' ∧ x = x' ∧ z = z' := by
  have he : (fun i => v * x i) = fun i => v' * x' i :=
    funext fun i => congrFun h (some i)
  have hv : v = v' := by
    calc
      v = Nat.gcd q (univ.gcd fun i => v * x i) := (recover_scale hk hx).symm
      _ = v' := by rw [he, recover_scale hk' hx']
  subst v'
  have vp : 0 < v := Nat.pos_of_mul_pos_right (hk ▸ hq)
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left vp (hk.symm.trans hk'),
    funext fun i => Nat.eq_of_mul_eq_mul_left vp (congrFun he i), congrFun h none⟩

/-- The obstruction does not require primitivity of the first block or `v > 1`. -/
theorem missing_vz (x : ι → ℕ) (hq : 0 < q) (hv : v ∣ q) (hz : Nat.Coprime z v) :
    ¬ Rep (block v x z) q (v * z) := by
  rintro ⟨y, t, hy, ht, he⟩
  rw [Fintype.sum_option] at he
  simp only [block] at he
  have hd : v ∣ ∑ i, v * x i * y (some i) :=
    dvd_sum fun i _ => dvd_mul_of_dvd_left (dvd_mul_right v (x i)) _
  have hzdiv : v ∣ z * y none := by
    have hsum : v ∣ (z * y none + ∑ i, v * x i * y (some i)) + q * t := by
      rw [he]
      exact dvd_mul_right _ _
    exact (Nat.dvd_add_iff_left hd).mpr
      ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hv t)).mpr hsum)
  have hl : v ≤ y none := Nat.le_of_dvd (hy none) (hz.symm.dvd_of_dvd_mul_left hzdiv)
  have hlt : v * z ≤ z * y none := (Nat.mul_comm v z).le.trans (Nat.mul_le_mul_left z hl)
  have htq := Nat.mul_pos hq ht
  omega

theorem vz_le_f (hq : 0 < q) (hk : q = v * k) (hx : Primitive x k) (hz : Nat.Coprime z v) :
    v * z ≤ f (block v x z) q :=
  gap_le (primitive_block hk hx hz) (missing_vz x hq ⟨k, hk⟩ hz)


/-! ## The common real threshold -/

/-- With `n` indexed entries besides `q`, the exponent in the denominator is `1/n`. -/
noncomputable def Z (a : ι → ℕ) (q : ℕ) : ℝ :=
  (f a q : ℝ) / ((q : ℝ) * ∏ i, (a i : ℝ)) ^ (Fintype.card ι : ℝ)⁻¹

theorem Z_nonneg (a : ι → ℕ) (q : ℕ) : 0 ≤ Z a q := by
  unfold Z
  positivity

theorem Z_pow (a : ι → ℕ) (q : ℕ) (hn : Fintype.card ι ≠ 0) :
    Z a q ^ Fintype.card ι =
      (f a q : ℝ) ^ Fintype.card ι / ((q : ℝ) * ∏ i, (a i : ℝ)) := by
  rw [Z, div_pow, Real.rpow_inv_natCast_pow _ hn]
  positivity

theorem block_pow (v z : ℕ) (x : ι → ℕ) (q : ℕ) :
    Z (block v x z) q ^ (Fintype.card ι + 1) =
      (f (block v x z) q : ℝ) ^ (Fintype.card ι + 1) /
        (q * ((z : ℝ) * (v ^ Fintype.card ι * ∏ i, (x i : ℝ)))) := by
  rw [← Fintype.card_option, Z_pow _ _ (by simp), Fintype.prod_option]
  simp only [block, Nat.cast_mul, prod_mul_distrib, prod_const, card_univ]

theorem Z_block_lower (hq : 0 < q) (hk : q = v * k) (hx : Primitive x k)
    (hz : Nat.Coprime z v) (hz' : 0 < z) (hx' : ∀ i, 0 < x i) :
    (z : ℝ) ^ Fintype.card ι / ((k : ℝ) * ∏ i, (x i : ℝ)) ≤
      Z (block v x z) q ^ (Fintype.card ι + 1) := by
  have hv : 0 < v := Nat.pos_of_mul_pos_right (hk ▸ hq)
  have hh : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hq)
  have hp : 0 < ∏ i, (x i : ℝ) := prod_pos fun i _ => by exact_mod_cast hx' i
  have hf : (v : ℝ) * z ≤ f (block v x z) q := by exact_mod_cast vz_le_f hq hk hx hz
  rw [block_pow]
  calc
    _ = ((v : ℝ) * z) ^ (Fintype.card ι + 1) /
        (q * ((z : ℝ) * (v ^ Fintype.card ι * ∏ i, (x i : ℝ)))) := by
      rw [div_eq_div_iff (by positivity) (by positivity), hk, Nat.cast_mul, mul_pow,
        pow_succ, pow_succ (z : ℝ)]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hf _) (by positivity)

/-- All divisors satisfying the product budget give witnesses at a single threshold.
Only the product budget matters for this comparison. -/
theorem Z_block_gt {W R : ℝ} (hq : 0 < q) (hk : q = v * k) (hx : Primitive x k)
    (hz : Nat.Coprime z v) (hhalf : (q : ℝ) / 2 < z) (hx' : ∀ i, 0 < x i)
    (hW : 0 < W) (hprod : (k : ℝ) * ∏ i, (x i : ℝ) ≤ W ^ (Fintype.card ι + 1))
    (hR : R ^ (Fintype.card ι + 1) = (q : ℝ) ^ Fintype.card ι /
      (2 ^ (Fintype.card ι + 1) * W ^ (Fintype.card ι + 1))) :
    R < Z (block v x z) q := by
  have hh : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hq)
  have hp : 0 < ∏ i, (x i : ℝ) := prod_pos fun i _ => by exact_mod_cast hx' i
  have hz' : (0 : ℝ) < z := lt_trans (by positivity) hhalf
  apply lt_of_pow_lt_pow_left₀ (Fintype.card ι + 1) (Z_nonneg _ _)
  rw [hR]
  refine lt_of_lt_of_le ?_ (Z_block_lower hq hk hx hz (by exact_mod_cast hz') hx')
  calc
    _ < (q : ℝ) ^ Fintype.card ι / (2 ^ Fintype.card ι * W ^ (Fintype.card ι + 1)) := by
      apply div_lt_div_of_pos_left (by positivity) (by positivity)
      apply mul_lt_mul_of_pos_right _ (by positivity)
      rw [pow_succ]
      linarith [show (0 : ℝ) < 2 ^ Fintype.card ι by positivity]
    _ = ((q : ℝ) / 2) ^ Fintype.card ι / W ^ (Fintype.card ι + 1) := by
      rw [div_pow, div_div]
    _ ≤ _ := div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hhalf.le _)
      (by positivity) hprod


/-! ## Small positive representatives of every residue -/

/-- Remove the last generator from each representation in the first full period
after the last gap. The indexed coordinates stay positive. -/
theorem period_rep (hp : Primitive a q) (r : Fin q) :
    ∃ y : ι → ℕ, (∀ i, 0 < y i) ∧ (∑ i, a i * y i) ≤ f a q ∧
      (∑ i, a i * y i) ≡ f a q + 1 + r.val [MOD q] := by
  obtain ⟨y, t, hy, ht, he⟩ := rep_of_lt hp
    (show f a q < f a q + 1 + r.val by omega)
  refine ⟨y, hy, ?_, ?_⟩
  · have hq : q ≤ q * t := Nat.le_mul_of_pos_right q ht
    omega
  · rw [← he]
    exact (Nat.add_mul_mod_self_left ..).symm

/-- The representatives give an injection into the integral box, with no asymptotic loss. -/
theorem card_box_lower (hp : Primitive a q) (ha : ∀ i, 0 < a i) :
    q ≤ ∏ i, f a q / a i := by
  classical
  choose y hy hsum hmod using period_rep hp
  have hbound (r : Fin q) (i : ι) : y r i ≤ f a q / a i := by
    apply (Nat.le_div_iff_mul_le (ha i)).mpr
    rw [Nat.mul_comm]
    exact (single_le_sum (f := fun j => a j * y r j) (by intros; exact Nat.zero_le _)
      (mem_univ i)).trans (hsum r)
  let u : Fin q → ∀ i, Fin (f a q / a i) :=
    fun r i => ⟨y r i - 1, Nat.sub_lt_right_of_lt_add (hy r i) (by have := hbound r i; omega)⟩
  have hinj : Function.Injective u := by
    intro r s hrs
    have hxy : y r = y s := by
      funext i
      have he : y r i - 1 = y s i - 1 := congrArg Fin.val (congrFun hrs i)
      have := hy r i
      have := hy s i
      omega
    have hr := hmod r
    rw [hxy] at hr
    exact Fin.ext ((Nat.ModEq.add_left_cancel' _ (hr.symm.trans (hmod s))).eq_of_lt_of_lt
      r.isLt s.isLt)
  simpa only [Fintype.card_fin, Fintype.card_pi] using Fintype.card_le_of_injective u hinj

theorem prod_le_f_pow (hp : Primitive a q) (ha : ∀ i, 0 < a i) :
    q * ∏ i, a i ≤ f a q ^ Fintype.card ι := by
  calc
    _ ≤ (∏ i, f a q / a i) * (∏ i, a i) :=
      Nat.mul_le_mul_right _ (card_box_lower hp ha)
    _ = ∏ i, f a q / a i * a i := prod_mul_distrib.symm
    _ ≤ ∏ _ : ι, f a q := prod_le_prod' fun i _ => Nat.div_mul_le_self _ _
    _ = _ := by simp

/-- The baseline in the weak tail constant. -/
theorem one_le_Z (hp : Primitive a q) (hq : 0 < q) (ha : ∀ i, 0 < a i)
    (hn : Fintype.card ι ≠ 0) : 1 ≤ Z a q := by
  have hp' : 0 < ∏ i, (a i : ℝ) := prod_pos fun i _ => by exact_mod_cast ha i
  by_contra! h
  have hpow := pow_lt_pow_left₀ h (Z_nonneg _ _) hn
  rw [Z_pow _ _ hn, one_pow, div_lt_one (by positivity)] at hpow
  have hle : (q : ℝ) * ∏ i, (a i : ℝ) ≤ (f a q : ℝ) ^ Fintype.card ι := by
    exact_mod_cast prod_le_f_pow hp ha
  exact hpow.not_ge hle


/-! ## The factor one third for every nonzero relation -/

/-- Move a positive step of size at most half a period into its middle third. -/
private theorem step_middle {Q s : ℤ} (hs : 0 < s) (hb : 2 * s ≤ Q) :
    ∃ r : ℤ, Q ≤ 3 * (s * r) ∧ 3 * (s * r) ≤ 2 * Q := by
  by_cases h : Q ≤ 3 * s
  · exact ⟨1, by omega, by omega⟩
  have hd : 0 < 3 * s := by omega
  have h₁ := Int.ediv_mul_le Q hd.ne'
  have h₂ := Int.lt_ediv_add_one_mul_self Q hd
  refine ⟨Q / (3 * s) + 1, ?_, ?_⟩ <;> linarith

private theorem reduced_middle {Q t : ℤ} (hQ : 0 < Q) (ht : ¬ Q ∣ t) :
    ∃ r b : ℤ, Q ≤ 3 * (t * r - Q * b) ∧ 3 * (t * r - Q * b) ≤ 2 * Q := by
  have hn : t % Q ≠ 0 := mt Int.dvd_iff_emod_eq_zero.mpr ht
  have h₁ := Int.emod_nonneg t hQ.ne'
  have h₂ := Int.emod_lt_of_pos t hQ
  have h₃ := Int.emod_add_mul_ediv t Q
  by_cases h : 2 * (t % Q) ≤ Q
  · obtain ⟨r, hr⟩ := step_middle (by omega : 0 < t % Q) h
    refine ⟨r, t / Q * r, ?_⟩
    rwa [← mul_assoc, ← sub_mul, show t - Q * (t / Q) = t % Q by omega]
  · obtain ⟨r, hr⟩ := step_middle (by omega : 0 < Q - t % Q)
      (by omega : 2 * (Q - t % Q) ≤ Q)
    refine ⟨-r, -(t / Q + 1) * r, ?_⟩
    have he : t * -r - Q * (-(t / Q + 1) * r) = (Q - t % Q) * r := by
      rw [show Q - t % Q = Q - (t - Q * (t / Q)) by omega]
      ring
    rwa [he]

/-- A nonzero cyclic subgroup contains a residue at distance at least one third
of the period from zero. This includes the subgroup of order two. -/
theorem far_residue {Q t : ℤ} (hQ : 0 < Q) (ht : ¬ Q ∣ t) :
    ∃ r : ℤ, ∀ u : ℤ, u ≡ t * r [ZMOD Q] → Q ≤ 3 * |u| := by
  obtain ⟨r, b, hlo, hhi⟩ := reduced_middle hQ ht
  refine ⟨r, fun u hu => ?_⟩
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hu
  by_cases h : c ≤ b
  · have hm := mul_le_mul_of_nonneg_left h hQ.le
    linarith [le_abs_self u]
  · have hm := mul_le_mul_of_nonneg_left (show b + 1 ≤ c by omega) hQ.le
    linarith [neg_le_abs u]

theorem residue_rep (hp : Primitive a q) (hq : 0 < q) (r : ℤ) :
    ∃ y : ι → ℕ, (∀ i, 0 < y i) ∧ (∑ i, a i * y i) ≤ f a q ∧
      (↑(∑ i, a i * y i : ℕ) : ℤ) ≡ r [ZMOD q] := by
  let s : ℤ := f a q + 1
  have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
  have hm := Int.emod_nonneg (r - s) hq'.ne'
  have hl := Int.emod_lt_of_pos (r - s) hq'
  let j : Fin q := ⟨((r - s) % q).toNat, by omega⟩
  obtain ⟨y, hy, hyf, hym⟩ := period_rep hp j
  refine ⟨y, hy, hyf, (Int.natCast_modEq_iff.mpr hym).trans ?_⟩
  have he : ((r - s) % q) ≡ r - s [ZMOD q] := Int.emod_emod ..
  have hshift := he.add_left s
  rw [add_sub_cancel] at hshift
  have hj : (j.val : ℤ) = (r - s) % q := Int.toNat_of_nonneg hm
  push_cast
  rw [hj]
  exact hshift

theorem coord_le_f (hp : Primitive a q) (hq : 0 < q) (i : ι) : a i ≤ f a q := by
  obtain ⟨y, hy, hyf, _⟩ := period_rep hp ⟨0, hq⟩
  exact (Nat.le_mul_of_pos_right _ (hy i)).trans
    ((single_le_sum (f := fun j => a j * y j) (by intros; exact Nat.zero_le _)
      (mem_univ i)).trans hyf)

/-- Every nonzero integral relation has a large pairing with some nonnegative
coefficient vector of cost at most the positive Frobenius number. -/
theorem large_pairing {w : ι → ℤ} {t : ℤ} (hp : Primitive a q) (hq : 0 < q)
    (hw : ∃ i, w i ≠ 0) (hrel : ∀ i, w i ≡ t * (a i : ℤ) [ZMOD q]) :
    ∃ y : ι → ℕ, (∑ i, a i * y i) ≤ f a q ∧
      (q : ℤ) ≤ 3 * |∑ i, w i * (y i : ℤ)| := by
  classical
  have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
  by_cases ht : (q : ℤ) ∣ t
  · obtain ⟨i, hi⟩ := hw
    have hd : (q : ℤ) ∣ w i := Int.modEq_zero_iff_dvd.mp
      ((hrel i).trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left ht _)))
    have hle := Int.le_of_dvd (abs_pos.mpr hi) ((dvd_abs _ _).mpr hd)
    refine ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
    · simpa [mul_ite] using coord_le_f hp hq i
    · simpa [mul_ite, Nat.cast_ite] using (show (q : ℤ) ≤ 3 * |w i| by omega)
  · obtain ⟨r, hr⟩ := far_residue hq' ht
    obtain ⟨y, _, hyf, hym⟩ := residue_rep hp hq r
    refine ⟨y, hyf, hr _ ?_⟩
    apply Int.ModEq.trans _ (hym.mul_left t)
    rw [Int.modEq_iff_dvd]
    push_cast
    rw [mul_sum, ← sum_sub_distrib]
    apply dvd_sum
    intro i _
    rw [← mul_assoc]
    exact Int.modEq_iff_dvd.mp ((hrel i).mul_right _)

/-- In particular the estimate is uniform in the choice of the relation. -/
theorem relation_lower {w : ι → ℤ} {t : ℤ} {D : ℝ}
    (hp : Primitive a q) (hq : 0 < q)
    (hw : ∃ i, w i ≠ 0) (hrel : ∀ i, w i ≡ t * (a i : ℤ) [ZMOD q])
    (hD : 0 ≤ D) (hb : ∀ i, |(w i : ℝ)| ≤ D * (a i : ℝ)) :
    (q : ℝ) / 3 ≤ f a q * D := by
  obtain ⟨y, hyf, hyw⟩ := large_pairing hp hq hw hrel
  have hl : (q : ℝ) ≤ 3 * |∑ i, (w i : ℝ) * (y i : ℝ)| := by exact_mod_cast hyw
  have hsum : (∑ i, (a i : ℝ) * y i) ≤ f a q := by exact_mod_cast hyf
  calc
    _ ≤ |∑ i, (w i : ℝ) * (y i : ℝ)| := by linarith
    _ ≤ ∑ i, |(w i : ℝ) * (y i : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, D * ((a i : ℝ) * y i) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ y i by positivity), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb i) (Nat.cast_nonneg _)
    _ ≤ _ := by rw [← mul_sum, mul_comm (f a q : ℝ)]; exact mul_le_mul_of_nonneg_left hsum hD


/-! ## The actual weighted minimum -/

section Minimum

variable [Nonempty ι]

/-- The nonzero vectors of `ℤa + qℤⁿ`. -/
def relations (a : ι → ℕ) (q : ℕ) : Set (ι → ℤ) :=
  {w | (∃ i, w i ≠ 0) ∧ ∃ t : ℤ, ∀ i, w i ≡ t * (a i : ℤ) [ZMOD q]}

/-- Maximum of the absolute coordinate ratios. -/
noncomputable def cost (a : ι → ℕ) (w : ι → ℤ) : ℝ :=
  univ.sup' univ_nonempty fun i => |(w i : ℝ)| / (a i : ℝ)

/-- The infimum below is attained, as shown by `D_isLeast`. -/
noncomputable def D (a : ι → ℕ) (q : ℕ) : ℝ :=
  sInf (cost a '' relations a q)

private def unitsCost (a : ι → ℕ) (w : ι → ℤ) : ℕ :=
  univ.sup fun i => (w i).natAbs * ((∏ j, a j) / a i)

/-- The ratios have a common denominator independent of the relation. -/
private theorem cost_scaled (ha : ∀ i, 0 < a i) (w : ι → ℤ) :
    cost a w = (unitsCost a w : ℝ) / (↑(∏ j, a j : ℕ) : ℝ) := by
  let p := ∏ j, a j
  have hp : 0 < p := prod_pos fun i _ => ha i
  let c : ι → ℕ := fun i => (w i).natAbs * (p / a i)
  have he (i : ι) : |(w i : ℝ)| / a i = (c i : ℝ) / p := by
    have hi := ha i
    have hdiv : (↑(p / a i) : ℝ) * a i = (p : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (dvd_prod_of_mem a (mem_univ i))
    rw [div_eq_div_iff (by positivity) (by positivity)]
    simp only [c, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, mul_assoc, hdiv]
  change cost a w = ((univ.sup c : ℕ) : ℝ) / p
  apply le_antisymm
  · apply sup'_le
    intro i hi
    rw [he]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_sup (f := c) hi)) (by positivity)
  · obtain ⟨i, hi, hh⟩ := univ.exists_mem_eq_sup univ_nonempty c
    rw [hh, ← he]
    exact le_sup' (fun j => |(w j : ℝ)| / (a j : ℝ)) hi

theorem D_isLeast (ha : ∀ i, 0 < a i) (q : ℕ) :
    IsLeast (cost a '' relations a q) (D a q) := by
  have hne : (relations a q).Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨fun j => a j, ⟨i, by simp [(ha i).ne']⟩, 1, fun j => ?_⟩
    simp
  obtain ⟨w, hw, hwmin⟩ := Nat.sInf_mem (hne.image (unitsCost a))
  have hleast : IsLeast (cost a '' relations a q) (cost a w) := by
    refine ⟨⟨w, hw, rfl⟩, ?_⟩
    rintro _ ⟨w', hw', rfl⟩
    rw [cost_scaled ha, cost_scaled ha w', hwmin]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (Nat.sInf_le ⟨w', hw', rfl⟩)
  rwa [D, hleast.csInf_eq]

theorem cost_le_iff (ha : ∀ i, 0 < a i) {w : ι → ℤ} {B : ℝ} :
    cost a w ≤ B ↔ ∀ i, |(w i : ℝ)| ≤ B * (a i : ℝ) := by
  simp only [cost, sup'_le_iff, mem_univ, forall_true_left]
  exact forall_congr' fun i => div_le_iff₀ (by exact_mod_cast ha i)

theorem D_le_of_relation {w : ι → ℤ} {B : ℝ} (ha : ∀ i, 0 < a i)
    (hw : w ∈ relations a q) (hb : ∀ i, |(w i : ℝ)| ≤ B * (a i : ℝ)) :
    D a q ≤ B :=
  ((D_isLeast ha q).2 ⟨w, hw, rfl⟩).trans ((cost_le_iff ha).mpr hb)

/-- Lower half of the two-sided estimate, with the actual minimum and last gap. -/
theorem fD_lower (hp : Primitive a q) (hq : 0 < q) (ha : ∀ i, 0 < a i) :
    (q : ℝ) / 3 ≤ f a q * D a q := by
  obtain ⟨w, ⟨hw, t, hrel⟩, he⟩ := (D_isLeast ha q).1
  rw [← he]
  have hnn : 0 ≤ cost a w := by rw [cost_scaled ha]; positivity
  exact relation_lower hp hq hw hrel hnn ((cost_le_iff ha).mp le_rfl)

end Minimum


/-! ## Counting choices for the distinguished generator -/

/-- The top half of the interval, with coprimality imposed only relative to `v`. -/
def topHalf (q v : ℕ) : Finset ℕ :=
  (Ioc (q / 2) q).filter (fun z => Nat.Coprime z v)

theorem mem_topHalf {z q v : ℕ} :
    z ∈ topHalf q v ↔ q < 2 * z ∧ z ≤ q ∧ Nat.Coprime z v := by
  simp only [topHalf, mem_filter, mem_Ioc]
  omega

/-- Count complete blocks backwards from `q`, including the case `v = 1`. -/
theorem card_topHalf (hv : 0 < v) (hk : q = v * k) :
    k / 2 * v.totient ≤ (topHalf q v).card := by
  let S := range (k / 2) ×ˢ ((range v).filter (fun b => Nat.Coprime v b))
  have hs : S.card = k / 2 * v.totient := by
    simp only [S, card_product, card_range, Nat.totient_eq_card_coprime]
  let code (p : ℕ × ℕ) := p.2 + v * p.1
  have hsmall (p : ℕ × ℕ) (hp : p ∈ S) : 2 * code p < q := by
    obtain ⟨hj, hb⟩ := mem_product.mp hp
    have h₁ := mem_range.mp hj
    have h₂ := mem_range.mp (mem_filter.mp hb).1
    have h₃ : 2 * (p.1 + 1) ≤ k := by omega
    have h₄ := Nat.mul_le_mul_left v h₃
    rw [hk]
    dsimp only [code]
    nlinarith
  rw [← hs]
  apply card_le_card_of_injOn (fun p => q - code p)
  · intro p hp
    have hlt := hsmall p hp
    have hb := (mem_filter.mp (mem_product.mp hp).2).2
    change q - code p ∈ topHalf q v
    apply mem_topHalf.mpr
    refine ⟨by omega, by omega, ?_⟩
    have hc : Nat.Coprime (code p) v := (Nat.coprime_add_mul_left_left ..).mpr hb.symm
    let d := Nat.gcd (q - code p) v
    have hdv : d ∣ v := Nat.gcd_dvd_right ..
    have hdq : d ∣ q := hdv.trans ⟨k, hk⟩
    have hdc : d ∣ code p := by
      have hd : d ∣ q - code p := Nat.gcd_dvd_left ..
      exact (Nat.dvd_add_iff_right hd).mpr (by rwa [Nat.sub_add_cancel (by omega : code p ≤ q)])
    exact Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hdc hdv)
  · intro p hp r hr he
    change q - code p = q - code r at he
    have hp' := hsmall p hp
    have hr' := hsmall r hr
    have hh : code p = code r := by omega
    have hp₂ := mem_range.mp (mem_filter.mp (mem_product.mp hp).2).1
    have hr₂ := mem_range.mp (mem_filter.mp (mem_product.mp hr).2).1
    have hmod := congrArg (fun m => m % v) hh
    have hdiv := congrArg (fun m => m / v) hh
    simp only [code, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp₂, Nat.mod_eq_of_lt hr₂] at hmod
    simp only [code, Nat.add_mul_div_left _ _ hv, Nat.div_eq_of_lt hp₂,
      Nat.div_eq_of_lt hr₂, zero_add] at hdiv
    exact Prod.ext hdiv hmod


/-! ## A finite counting inequality at one common threshold -/

/-- All ordered primitive tuples with entries in `[1,q]` and fixed last generator `q`. -/
noncomputable def sample (ι : Type*) [Fintype ι] (q : ℕ) : Finset (ι → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : ι => Icc 1 q).filter (fun a => Primitive a q)

theorem mem_sample : a ∈ sample ι q ↔ (∀ i, 0 < a i ∧ a i ≤ q) ∧ Primitive a q := by
  classical
  simp only [sample, mem_filter, Fintype.mem_piFinset, mem_Icc, Nat.succ_le_iff]

theorem sample_card_le (ι : Type*) [Fintype ι] (q : ℕ) :
    (sample ι q).card ≤ q ^ Fintype.card ι := by
  classical
  apply le_trans (card_filter_le _ _)
  simp [Fintype.card_piFinset, Nat.card_Icc]

/-- The exact strict tail. -/
noncomputable def tail (ι : Type*) [Fintype ι] (q : ℕ) (R : ℝ) : Finset (ι → ℕ) :=
  (sample ι q).filter (fun a => R < Z a q)

theorem mem_tail {R : ℝ} :
    a ∈ tail ι q R ↔ ((∀ i, 0 < a i ∧ a i ≤ q) ∧ Primitive a q) ∧ R < Z a q := by
  rw [tail, mem_filter, mem_sample]

theorem tail_eq_sample {R : ℝ} (hn : Fintype.card ι ≠ 0) (hq : 0 < q) (hR : R < 1) :
    tail ι q R = sample ι q := by
  apply filter_true_of_mem
  intro a ha
  obtain ⟨ha', hp⟩ := mem_sample.mp ha
  exact hR.trans_le (one_le_Z hp hq (fun i => (ha' i).1) hn)

/-- A weighted family of divisors may be used simultaneously. The sets of `x` can
be constructed by any means, for example disjoint boxes with a product budget. -/
theorem count_tail_blocks {W R : ℝ} (hq : 0 < q) (hW : 0 < W)
    (hR : R ^ (Fintype.card ι + 1) = (q : ℝ) ^ Fintype.card ι /
      (2 ^ (Fintype.card ι + 1) * W ^ (Fintype.card ι + 1)))
    (K : Finset ℕ) (V : ℕ → ℕ) (X : ℕ → Finset (ι → ℕ))
    (hK : ∀ k ∈ K, q = V k * k)
    (hX : ∀ k ∈ K, ∀ x ∈ X k, Primitive x k ∧ (∀ i, 0 < x i ∧ x i ≤ k) ∧
      (k : ℝ) * ∏ i, (x i : ℝ) ≤ W ^ (Fintype.card ι + 1)) :
    (∑ k ∈ K, (X k).card * (k / 2 * (V k).totient)) ≤ (tail (Option ι) q R).card := by
  classical
  let S := K.sigma (fun k => X k ×ˢ topHalf q (V k))
  have hV (k : ℕ) (hk : k ∈ K) : 0 < V k :=
    Nat.pos_of_mul_pos_right (hK k hk ▸ hq)
  have hc : (∑ k ∈ K, (X k).card * (k / 2 * (V k).totient)) ≤ S.card := by
    simp only [S, card_sigma, card_product]
    exact sum_le_sum fun k hk => Nat.mul_le_mul_left _ (card_topHalf (hV k hk) (hK k hk))
  apply le_trans hc
  apply card_le_card_of_injOn (fun p => block (V p.1) p.2.1 p.2.2)
  · rintro ⟨k, x, z⟩ h
    obtain ⟨hk, hpair⟩ := mem_sigma.mp h
    obtain ⟨hx, hz⟩ := mem_product.mp hpair
    obtain ⟨hprim, hb, hprod⟩ := hX k hk x hx
    obtain ⟨hhalf, hzq, hcop⟩ := mem_topHalf.mp hz
    change q < 2 * z at hhalf
    change block (V k) x z ∈ tail (Option ι) q R
    have hreal : (q : ℝ) / 2 < z := by
      have : (q : ℝ) < 2 * z := by exact_mod_cast hhalf
      linarith
    refine mem_tail.mpr ⟨⟨?_, primitive_block (hK k hk) hprim hcop⟩,
      Z_block_gt hq (hK k hk) hprim hcop hreal (fun i => (hb i).1) hW hprod hR⟩
    rintro (_ | i)
    · exact ⟨by change 0 < z; omega, hzq⟩
    · exact ⟨Nat.mul_pos (hV k hk) (hb i).1,
        (Nat.mul_le_mul_left _ (hb i).2).trans_eq (hK k hk).symm⟩
  · rintro ⟨k, x, z⟩ h ⟨k', x', z'⟩ h' he
    obtain ⟨hk, hp⟩ := mem_sigma.mp h
    obtain ⟨hk', hp'⟩ := mem_sigma.mp h'
    obtain ⟨_, hkk, hxx, hzz⟩ := block_unique hq (hK k hk) (hK k' hk')
      (hX k hk x (mem_product.mp hp).1).1 (hX k' hk' x' (mem_product.mp hp').1).1
      (show block (V k) x z = block (V k') x' z' from he)
    rw [hkk, hxx, hzz]


/-! ## The supremum of the normalized tail -/

/-- The finite weak tail at a positive real threshold. -/
noncomputable def weak (ι : Type*) [Fintype ι] (q : ℕ) (R : ℝ) : ℝ :=
  R ^ Fintype.card ι * (tail ι q R).card / (sample ι q).card

/-- The weak tail constant at fixed last generator `q`. -/
noncomputable def C (ι : Type*) [Fintype ι] (q : ℕ) : ℝ :=
  sSup (weak ι q '' Set.Ioi 0)

/-- A finite moment supplies a finite upper bound for the supremum definition. -/
theorem weak_bounded (ι : Type*) [Fintype ι] (q : ℕ) :
    BddAbove (weak ι q '' Set.Ioi 0) := by
  refine ⟨(∑ a ∈ sample ι q, Z a q ^ Fintype.card ι) / (sample ι q).card, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  change 0 < R at hR
  unfold weak
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = ∑ _ ∈ tail ι q R, R ^ Fintype.card ι := by simp [mul_comm]
    _ ≤ ∑ a ∈ tail ι q R, Z a q ^ Fintype.card ι := by
      exact sum_le_sum fun a ha => pow_le_pow_left₀ hR.le (mem_tail.mp ha).2.le _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun a _ _ => pow_nonneg (Z_nonneg _ _) _)

theorem weak_le_C (ι : Type*) [Fintype ι] (q : ℕ) {R : ℝ} (hR : 0 < R) :
    weak ι q R ≤ C ι q :=
  le_csSup (weak_bounded ι q) ⟨R, hR, rfl⟩

theorem sample_card_pos (ι : Type*) [Fintype ι] [Nonempty ι] {q : ℕ} (hq : 0 < q) :
    0 < (sample ι q).card := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact card_pos.mpr ⟨fun _ => 1, mem_sample.mpr
    ⟨fun _ => ⟨Nat.zero_lt_one, hq⟩, fun _ _ hd => Nat.dvd_one.mp (hd i)⟩⟩

/-- The strict inequality in the tail gives the baseline via thresholds below one. -/
theorem one_le_C (ι : Type*) [Fintype ι] [Nonempty ι] {q : ℕ} (hq : 0 < q) :
    1 ≤ C ι q := by
  have hC : 0 ≤ C ι q := le_trans (by unfold weak; positivity) (weak_le_C ι q zero_lt_one)
  by_contra! h
  let A := (C ι q + 1) / 2
  have ha : 0 < A := by unfold A; linarith
  let R := A ^ (Fintype.card ι : ℝ)⁻¹
  have hr : 0 < R := Real.rpow_pos_of_pos ha _
  have he : R ^ Fintype.card ι = A := Real.rpow_inv_natCast_pow ha.le Fintype.card_ne_zero
  have hr' : R < 1 := by
    apply lt_of_pow_lt_pow_left₀ (Fintype.card ι) zero_le_one
    rw [he, one_pow]
    unfold A
    linarith
  have hs : (0 : ℝ) < (sample ι q).card := by exact_mod_cast sample_card_pos ι hq
  have hm := weak_le_C ι q hr
  rw [weak, he, tail_eq_sample Fintype.card_ne_zero hq hr', mul_div_cancel_right₀ _ hs.ne'] at hm
  unfold A at hm
  linarith

/-- The counting estimate implies a lower bound for the actual supremum.
In the logarithmic application `L` is a constant times `(log W)^(n-2)`. -/
theorem blocks_le_C {W L : ℝ} (hq : 0 < q) (hW : 0 < W)
    (K : Finset ℕ) (V : ℕ → ℕ) (X : ℕ → Finset (ι → ℕ))
    (hK : ∀ k ∈ K, q = V k * k ∧ 2 ≤ k)
    (hX : ∀ k ∈ K, ∀ x ∈ X k, Primitive x k ∧ (∀ i, 0 < x i ∧ x i ≤ k) ∧
      (k : ℝ) * ∏ i, (x i : ℝ) ≤ W ^ (Fintype.card ι + 1))
    (hsize : ∀ k ∈ K, L * W ^ (Fintype.card ι + 1) ≤ (X k).card * (k : ℝ)) :
    L / (3 * 2 ^ (Fintype.card ι + 1)) * (∑ k ∈ K, ((V k).totient : ℝ) / q) ≤
      C (Option ι) q := by
  let n := Fintype.card ι + 1
  let A := (q : ℝ) ^ Fintype.card ι / (2 ^ n * W ^ n)
  have ha : 0 < A := by unfold A; positivity
  let R := A ^ (n : ℝ)⁻¹
  have hr : 0 < R := Real.rpow_pos_of_pos ha _
  have he : R ^ n = A := Real.rpow_inv_natCast_pow ha.le (Nat.succ_ne_zero _)
  have hc := count_tail_blocks hq hW he K V X (fun k hk => (hK k hk).1) hX
  have hsum : L * W ^ n / 3 * ∑ k ∈ K, ((V k).totient : ℝ) ≤ (tail (Option ι) q R).card := by
    rw [mul_sum]
    apply le_trans _ (Nat.cast_le.mpr hc)
    push_cast
    apply sum_le_sum
    intro k hk
    have hk' := (hK k hk).2
    have hfloor : (k : ℝ) ≤ 3 * (↑(k / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show k ≤ 3 * (k / 2) by omega)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hprod := mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg (X k).card)
    have hcard : L * W ^ n ≤ (X k).card * (k : ℝ) := hsize k hk
    linarith
  have hs : (0 : ℝ) < (sample (Option ι) q).card := by
    exact_mod_cast sample_card_pos (Option ι) hq
  have hsample : ((sample (Option ι) q).card : ℝ) ≤ (q : ℝ) ^ n := by
    have hm := sample_card_le (Option ι) q
    rw [Fintype.card_option] at hm
    exact_mod_cast hm
  apply le_trans _ (weak_le_C (Option ι) q hr)
  rw [weak, Fintype.card_option]
  change _ ≤ R ^ n * (tail (Option ι) q R).card / (sample (Option ι) q).card
  rw [he]
  calc
    _ = A * (L * W ^ n / 3 * ∑ k ∈ K, ((V k).totient : ℝ)) / (q : ℝ) ^ n := by
      simp_rw [div_eq_mul_inv (↑(Nat.totient _) : ℝ) (q : ℝ)]
      rw [← sum_mul]
      unfold A n
      rw [pow_succ (q : ℝ)]
      field_simp
    _ ≤ A * (tail (Option ι) q R).card / (q : ℝ) ^ n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum ha.le) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hs hsample


/-! ## Primitive points in disjoint boxes -/

/-- Integer coordinates in the intervals `(Aᵢ, 8 Aᵢ]`. -/
noncomputable def octBox (A : ι → ℕ) : Finset (ι → ℕ) := by
  classical
  exact Fintype.piFinset fun i => Ioc (A i) (8 * A i)

noncomputable def primitiveBox (A : ι → ℕ) (k : ℕ) : Finset (ι → ℕ) := by
  classical
  exact (octBox A).filter (fun x => Primitive x k)

theorem mem_octBox {A x : ι → ℕ} :
    x ∈ octBox A ↔ ∀ i, A i < x i ∧ x i ≤ 8 * A i := by
  classical
  simp only [octBox, Fintype.mem_piFinset, mem_Ioc]

theorem mem_primitiveBox {A x : ι → ℕ} :
    x ∈ primitiveBox A k ↔ (∀ i, A i < x i ∧ x i ≤ 8 * A i) ∧ Primitive x k := by
  classical
  simp only [primitiveBox, mem_filter, mem_octBox]

theorem card_octBox (A : ι → ℕ) : (octBox A).card = ∏ i, 7 * A i := by
  classical
  simp only [octBox, Fintype.card_piFinset, Nat.card_Ioc]
  apply prod_congr rfl
  intro i _
  omega

private noncomputable def multipleBox (A : ι → ℕ) (d : ℕ) : Finset (ι → ℕ) := by
  classical
  exact Fintype.piFinset fun i => (Ioc 0 (8 * A i)).filter fun b => d ∣ b

private theorem multiples_le (a d : ℕ) (hd : 0 < d) :
    ((Ioc 0 a).filter fun b => d ∣ b).card ≤ a / d := by
  have h := Nat.card_Ioc 0 (a / d)
  rw [Nat.sub_zero] at h
  apply le_trans _ h.le
  apply card_le_card_of_injOn (fun b => b / d)
  · intro b hb
    obtain ⟨hi, hdiv⟩ := mem_filter.mp hb
    obtain ⟨hp, hle⟩ := mem_Ioc.mp hi
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hdiv) hd, Nat.div_le_div_right hle⟩
  · intro b hb c hc he
    change b / d = c / d at he
    exact (Nat.div_mul_cancel (mem_filter.mp hb).2).symm.trans
      ((congrArg (· * d) he).trans (Nat.div_mul_cancel (mem_filter.mp hc).2))

private theorem multipleBox_le (A : ι → ℕ) {d : ℕ} (hd : 2 ≤ d)
    (hn : 2 ≤ Fintype.card ι) :
    ((multipleBox A d).card : ℝ) ≤ (octBox A).card * ((64 / 49) * (1 / (d : ℝ) ^ 2)) := by
  classical
  let a : ℝ := 8 / (7 * d : ℝ)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : 0 < d := by omega
  have ha : a ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hp (i : ι) : (((Ioc 0 (8 * A i)).filter fun b => d ∣ b).card : ℝ) ≤
      ((7 : ℝ) * A i) * a := by
    have hb := (Nat.mul_le_mul_right d (multiples_le (8 * A i) d hd₀)).trans
      (Nat.div_mul_le_self (8 * A i) d)
    have hr : (((Ioc 0 (8 * A i)).filter fun b => d ∣ b).card : ℝ) * d ≤ 8 * (A i : ℝ) := by
      exact_mod_cast hb
    unfold a
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  calc
    _ ≤ ∏ i, ((7 : ℝ) * A i) * a := by
      rw [multipleBox, Fintype.card_piFinset, Nat.cast_prod]
      exact prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => hp i)
    _ = (octBox A).card * a ^ Fintype.card ι := by
      rw [prod_mul_distrib, prod_const, card_univ, card_octBox, Nat.cast_prod]
      push_cast
      rfl
    _ ≤ (octBox A).card * a ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by unfold a; positivity) ha hn) (by positivity)
    _ = _ := by
      unfold a
      rw [div_pow, mul_pow]
      ring

/-- A finite telescoping estimate. No evaluation of the zeta function is needed. -/
theorem sum_square_tail (k : ℕ) :
    (∑ j ∈ range k, 1 / ((j : ℝ) + 2) ^ 2) ≤ 3 / 4 := by
  have stronger (m : ℕ) :
      (∑ j ∈ range (m + 1), 1 / ((j : ℝ) + 2) ^ 2) + 1 / ((m : ℝ) + 2) ≤ 3 / 4 := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [sum_range_succ]
      push_cast
      have hs : 1 / ((m : ℝ) + 1 + 2) ^ 2 + 1 / ((m : ℝ) + 1 + 2) ≤
          1 / ((m : ℝ) + 2) := by
        field_simp
        linarith
      linarith
  cases k with
  | zero => norm_num
  | succ m => exact le_trans (le_add_of_nonneg_right (by positivity)) (stronger m)

/-- At least a 1/49 fraction survives the common-divisor test uniformly in `k`.
The dimension can be two, and the sides need not have comparable lengths. -/
theorem card_primitiveBox (A : ι → ℕ) (hk : 0 < k) (hn : 2 ≤ Fintype.card ι) :
    (octBox A).card ≤ 49 * (primitiveBox A k).card := by
  classical
  let bad := (octBox A).filter fun x => ¬ Primitive x k
  have hb : bad ⊆ (range k).biUnion (fun j => multipleBox A (j + 2)) := by
    intro x hx
    obtain ⟨hbox, hp⟩ := mem_filter.mp hx
    unfold Primitive at hp
    push Not at hp
    obtain ⟨d, hd, hdiv, hne⟩ := hp
    have hd' : 0 < d := Nat.pos_of_dvd_of_pos hd hk
    have hd'' := Nat.le_of_dvd hk hd
    refine mem_biUnion.mpr ⟨d - 2, mem_range.mpr (by omega), ?_⟩
    rw [show d - 2 + 2 = d by omega, multipleBox, Fintype.mem_piFinset]
    intro i
    obtain ⟨hl, hu⟩ := mem_octBox.mp hbox i
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hu⟩, hdiv i⟩
  have hbad : (bad.card : ℝ) ≤ (octBox A).card * (48 / 49 : ℝ) := by
    calc
      _ ≤ ∑ j ∈ range k, ((multipleBox A (j + 2)).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact Nat.cast_le.mpr ((card_le_card hb).trans card_biUnion_le)
      _ ≤ ∑ j ∈ range k, ((octBox A).card : ℝ) * ((64 / 49) * (1 / ((j : ℝ) + 2) ^ 2)) := by
        apply sum_le_sum
        intro j _
        simpa using multipleBox_le A (show 2 ≤ j + 2 by omega) hn
      _ = ((octBox A).card : ℝ) * ((64 / 49) * ∑ j ∈ range k, 1 / ((j : ℝ) + 2) ^ 2) := by
        rw [mul_sum, mul_sum]
      _ ≤ ((octBox A).card : ℝ) * ((64 / 49) * (3 / 4)) := by
        gcongr
        exact sum_square_tail k
      _ = _ := by ring
  have hall : (primitiveBox A k).card + bad.card = (octBox A).card :=
    card_filter_add_card_filter_not _
  have haux : (49 : ℝ) * bad.card ≤ 48 * (octBox A).card := by linarith
  have haux' : 49 * bad.card ≤ 48 * (octBox A).card := by exact_mod_cast haux
  omega


/-! ## An explicit family of disjoint boxes -/

private def sides (e : ι → ℕ) (i : ι) : ℕ := 8 ^ (e i - 1)

omit [Fintype ι] in
private theorem side_eq {e : ι → ℕ} (he : ∀ i, 0 < e i) (i : ι) :
    8 * sides e i = 8 ^ e i := by
  rw [sides, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ e i from he i)]

private theorem boxes_disjoint {e e' : ι → ℕ} (he : ∀ i, 0 < e i)
    (he' : ∀ i, 0 < e' i) (hne : e ≠ e') :
    Disjoint (primitiveBox (sides e) k) (primitiveBox (sides e') k) := by
  rw [disjoint_left]
  intro x hx hx'
  apply hne
  funext i
  obtain ⟨hl, hu⟩ := (mem_primitiveBox.mp hx).1 i
  obtain ⟨hl', hu'⟩ := (mem_primitiveBox.mp hx').1 i
  rw [side_eq he] at hu
  rw [side_eq he'] at hu'
  rcases lt_trichotomy (e i) (e' i) with h | h | h
  · exact False.elim (hl'.not_ge (hu.trans (Nat.pow_le_pow_right (by decide)
      (show e i ≤ e' i - 1 by omega))))
  · exact h
  · exact False.elim (hl.not_ge (hu'.trans (Nat.pow_le_pow_right (by decide)
      (show e' i ≤ e i - 1 by omega))))

private theorem side_card {e : ι → ℕ} (he : ∀ i, 0 < e i) (hk : 0 < k)
    (hn : 2 ≤ Fintype.card ι) :
    8 ^ (∑ i, e i) ≤ 49 * 8 ^ Fintype.card ι * (primitiveBox (sides e) k).card := by
  have hc : (∏ i, sides e i) ≤ (octBox (sides e)).card := by
    rw [card_octBox]
    exact prod_le_prod' fun i _ => Nat.le_mul_of_pos_left _ (by decide)
  calc
    _ = ∏ i, 8 * sides e i := by simp_rw [side_eq he, prod_pow_eq_pow_sum]
    _ = 8 ^ Fintype.card ι * ∏ i, sides e i := by
      rw [prod_mul_distrib, prod_const, card_univ]
    _ ≤ 8 ^ Fintype.card ι * (49 * (primitiveBox (sides e) k).card) :=
      Nat.mul_le_mul_left _ (hc.trans (card_primitiveBox _ hk hn))
    _ = _ := by ring

/-- Complete a choice of `r-1` exponents by the unique last exponent that
brings their sum to the budget `B`. -/
private def exponents (B : ℕ) {t : ℕ} (u : ι → Fin t) : Option ι → ℕ
  | some i => B / (Fintype.card ι + 1) + (u i).val
  | none => B - ∑ i, (B / (Fintype.card ι + 1) + (u i).val)

private theorem exponents_injective (B t : ℕ) :
    Function.Injective (exponents (ι := ι) B (t := t)) := by
  intro u v he
  funext i
  apply Fin.ext
  exact Nat.add_left_cancel (show B / (Fintype.card ι + 1) + (u i).val =
    B / (Fintype.card ι + 1) + (v i).val from congrFun he (some i))

/-- There are `t^(r-1)` choices giving positive exponents bounded by `12rt`.
The upper budget allows a full grid step of slack in the real scale. -/
private theorem exponent_bounds {r B t : ℕ} (hr : r = Fintype.card ι + 1)
    (hr₂ : 2 ≤ r) (ht : 3 ≤ t)
    (hlo : 8 * r * t * (r - 1) ≤ B) (hhi : B ≤ 8 * r * (t + 1) * r)
    (u : ι → Fin t) :
    (∑ i, exponents B u i) = B ∧ (∀ i, 0 < exponents B u i) ∧
      ∀ i, exponents B u i ≤ 12 * r * t := by
  let b := B / r
  have hr₀ : 0 < r := by omega
  have hb : 4 * r * t ≤ b := by
    apply (Nat.le_div_iff_mul_le hr₀).mpr
    have hh := Nat.mul_le_mul_left (4 * r * t) (show r ≤ 2 * (r - 1) by omega)
    nlinarith
  have hb' : b ≤ 8 * r * (t + 1) := by
    apply Nat.le_of_mul_le_mul_right _ hr₀
    exact (Nat.div_mul_le_self B r).trans hhi
  let S := ∑ i, (b + (u i).val)
  have hs : (r - 1) * b ≤ S := by
    have h : (∑ _ : ι, b) ≤ S := sum_le_sum fun i _ => Nat.le_add_right _ _
    simpa [hr] using h
  have hs' : S ≤ (r - 1) * (b + t) := by
    have h : S ≤ ∑ _ : ι, (b + t) := sum_le_sum fun i _ =>
      Nat.add_le_add_left (u i).isLt.le b
    simpa [hr] using h
  have hbl : b * r ≤ B := Nat.div_mul_le_self _ _
  have hbu : B < b * r + r := Nat.lt_div_mul_add hr₀
  have h₁ : 3 * r ≤ r * t := by nlinarith
  have h₂ : t ≤ r * t := by nlinarith
  have h₃ : S < B := by
    have hh := Nat.sub_add_cancel (show 1 ≤ r by omega)
    have he : (r - 1) * (b + t) + b + t = r * (b + t) := by
      rw [add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, hh]
    nlinarith
  have h₄ : B - S ≤ 12 * r * t := by
    have he : (r - 1) * b + b = r * b := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ r by omega)]
    have hh : B ≤ S + 12 * r * t := by nlinarith
    omega
  have h₅ : exponents B u none = B - S := by
    simp only [S, b, hr, exponents]
  have h₆ (i : ι) : exponents B u (some i) = b + (u i).val := by
    simp only [b, hr, exponents]
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.sum_option, h₅]
    simp_rw [h₆]
    exact Nat.sub_add_cancel h₃.le
  · rintro (_ | i)
    · rw [h₅]
      omega
    · rw [h₆]
      nlinarith
  · rintro (_ | i)
    · rwa [h₅]
    · rw [h₆]
      have hi := (u i).isLt
      nlinarith


/-- Bounded-product primitive vectors in the full box, before adjoining `z`. -/
noncomputable def smallProducts (ι : Type*) [Fintype ι] (k B : ℕ) : Finset (ι → ℕ) :=
  (sample ι k).filter fun x => (∏ i, x i) ≤ 8 ^ B

/-- Uniform integer count avoiding all endpoint conventions for logarithms. -/
theorem many_smallProducts {r B t : ℕ} (hr : r = Fintype.card ι + 1)
    (hr₂ : 2 ≤ r) (ht : 3 ≤ t) (hk : 8 ^ (12 * r * t) ≤ k)
    (hlo : 8 * r * t * (r - 1) ≤ B) (hhi : B ≤ 8 * r * (t + 1) * r) :
    t ^ Fintype.card ι * 8 ^ B ≤
      49 * 8 ^ r * (smallProducts (Option ι) k B).card := by
  classical
  let G (u : ι → Fin t) := primitiveBox (sides (exponents B u)) k
  have hb := exponent_bounds hr hr₂ ht hlo hhi
  have hsub : (univ.biUnion G) ⊆ smallProducts (Option ι) k B := by
    intro x hx
    obtain ⟨u, _, hxu⟩ := mem_biUnion.mp hx
    obtain ⟨hs, he, hh⟩ := hb u
    obtain ⟨hcoord, hprim⟩ := mem_primitiveBox.mp hxu
    have hupper (i : Option ι) : x i ≤ 8 ^ exponents B u i :=
      (hcoord i).2.trans_eq (side_eq he i)
    apply mem_filter.mpr
    refine ⟨mem_sample.mpr ⟨?_, hprim⟩, ?_⟩
    · intro i
      exact ⟨Nat.zero_le _ |>.trans_lt (hcoord i).1,
        (hupper i).trans ((Nat.pow_le_pow_right (by decide) (hh i)).trans hk)⟩
    · calc
        _ ≤ ∏ i, 8 ^ exponents B u i := prod_le_prod' fun i _ => hupper i
        _ = _ := by rw [prod_pow_eq_pow_sum, hs]
  have hdisj : (↑(univ : Finset (ι → Fin t)) : Set (ι → Fin t)).PairwiseDisjoint G := by
    intro u _ v _ hne
    exact boxes_disjoint (hb u).2.1 (hb v).2.1 (fun h => hne (exponents_injective B t h))
  have hk' : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hc (u : ι → Fin t) : 8 ^ B ≤ 49 * 8 ^ r * (G u).card := by
    have hw := side_card (k := k) (hb u).2.1 hk'
      (show 2 ≤ Fintype.card (Option ι) by rw [Fintype.card_option, ← hr]; exact hr₂)
    rwa [(hb u).1, Fintype.card_option, ← hr] at hw
  calc
    _ = ∑ _ : ι → Fin t, 8 ^ B := by simp
    _ ≤ ∑ u : ι → Fin t, 49 * 8 ^ r * (G u).card := sum_le_sum fun u _ => hc u
    _ = 49 * 8 ^ r * (univ.biUnion G).card := by rw [card_biUnion hdisj, mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card hsub)


/-! ## From the integer grid to a real multiplicative band -/

/-- The exact floor of the base-eight logarithm of the product budget, implemented
using an integer logarithm. -/
private noncomputable def budget (r k : ℕ) (W : ℝ) : ℕ :=
  Nat.log 8 ⌊W ^ (r + 1) / k⌋₊

private theorem budget_bracket {r k : ℕ} {W : ℝ} (h : 1 ≤ W ^ (r + 1) / k) :
    (8 : ℝ) ^ budget r k W ≤ W ^ (r + 1) / k ∧
    W ^ (r + 1) / k < 8 ^ (budget r k W + 1) := by
  have h₀ := Nat.floor_pos.mpr h
  unfold budget
  constructor
  · have hh := Nat.pow_log_le_self 8 h₀.ne'
    exact le_trans (by exact_mod_cast hh : (8 : ℝ) ^ Nat.log 8 ⌊W ^ (r + 1) / k⌋₊ ≤
      (⌊W ^ (r + 1) / k⌋₊ : ℝ)) (Nat.floor_le (by linarith))
  · have hh := (Nat.floor_lt (by linarith : 0 ≤ W ^ (r + 1) / k)).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 8) ⌊W ^ (r + 1) / k⌋₊)
    exact_mod_cast hh

private theorem band_bounds {r t k : ℕ} {W : ℝ}
    (hr₂ : 2 ≤ r) (ht : 3 ≤ t)
    (hW : (8 : ℝ) ^ (8 * r * t) ≤ W) (hW' : W ≤ 8 ^ (8 * r * (t + 1)))
    (hK : W ^ 3 ≤ (k : ℝ) ^ 2) (hK' : (k : ℝ) ≤ W ^ 2) :
    2 ≤ k ∧ 8 ^ (12 * r * t) ≤ k ∧ 1 ≤ W ^ (r + 1) / k ∧
    8 * r * t * (r - 1) ≤ budget r k W ∧ budget r k W ≤ 8 * r * (t + 1) * r := by
  have h₁ : 1 ≤ W := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8)).trans hW
  have hw₀ : 0 < W := by linarith
  have hk : W ≤ (k : ℝ) := by
    apply (pow_le_pow_iff_left₀ hw₀.le (Nat.cast_nonneg k) (show 2 ≠ 0 by decide)).mp
    exact (pow_le_pow_right₀ h₁ (show 2 ≤ 3 by decide)).trans hK
  have hk₀ : (0 : ℝ) < k := hw₀.trans_le hk
  have hk₁ : 8 ^ (12 * r * t) ≤ k := by
    have : (8 : ℝ) ^ (12 * r * t) ≤ k := by
      apply (pow_le_pow_iff_left₀ (by positivity) hk₀.le (show 2 ≠ 0 by decide)).mp
      rw [← pow_mul, show 12 * r * t * 2 = 8 * r * t * 3 by ring, pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hW 3).trans hK
    exact_mod_cast this
  have hk₂ : 2 ≤ k := by
    have hex : 1 ≤ 12 * r * t := by nlinarith
    exact (show 2 ≤ 8 ^ (1 : ℕ) by decide).trans ((Nat.pow_le_pow_right (by decide) hex).trans hk₁)
  have hlow : W ^ (r - 1) ≤ W ^ (r + 1) / k := by
    rw [le_div_iff₀ hk₀]
    apply le_trans (mul_le_mul_of_nonneg_left hK' (pow_nonneg hw₀.le _))
    rw [← pow_add, show r - 1 + 2 = r + 1 by omega]
  have hhigh : W ^ (r + 1) / k ≤ W ^ r := by
    rw [div_le_iff₀ hk₀, pow_succ]
    exact mul_le_mul_of_nonneg_left hk (pow_nonneg hw₀.le _)
  have hb := (one_le_pow₀ h₁).trans hlow
  obtain ⟨hbl, hbu⟩ := budget_bracket hb
  refine ⟨hk₂, hk₁, hb, ?_, ?_⟩
  · have hl : (8 : ℝ) ^ (8 * r * t * (r - 1)) < 8 ^ (budget r k W + 1) := by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hW _).trans_lt (hlow.trans_lt hbu)
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 8)).mp hl
    omega
  · apply (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 8)).mp
    rw [pow_mul]
    exact (hbl.trans hhigh).trans (pow_le_pow_left₀ hw₀.le hW' _)

private theorem budget_count {r t k : ℕ} {W : ℝ} (hr : r = Fintype.card ι + 1)
    (hr₂ : 2 ≤ r) (ht : 3 ≤ t)
    (hW : (8 : ℝ) ^ (8 * r * t) ≤ W) (hW' : W ≤ 8 ^ (8 * r * (t + 1)))
    (hK : W ^ 3 ≤ (k : ℝ) ^ 2) (hK' : (k : ℝ) ≤ W ^ 2) :
    (t : ℝ) ^ Fintype.card ι / (49 * 8 ^ (r + 1)) * W ^ (r + 1) ≤
      (smallProducts (Option ι) k (budget r k W)).card * (k : ℝ) := by
  obtain ⟨hk₂, hk, hb, hl, hu⟩ := band_bounds hr₂ ht hW hW' hK hK'
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hsize : (t : ℝ) ^ Fintype.card ι * 8 ^ budget r k W ≤
      49 * 8 ^ r * (smallProducts (Option ι) k (budget r k W)).card := by
    exact_mod_cast many_smallProducts hr hr₂ ht hk hl hu
  have hupper := (div_lt_iff₀ hk₀).mp (budget_bracket hb).2
  calc
    _ ≤ (t : ℝ) ^ Fintype.card ι / (49 * 8 ^ (r + 1)) *
        (8 ^ (budget r k W + 1) * k) :=
      mul_le_mul_of_nonneg_left hupper.le (by positivity)
    _ = ((t : ℝ) ^ Fintype.card ι * 8 ^ budget r k W) / (49 * 8 ^ r) * k := by
      rw [pow_succ, pow_succ]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (by positivity)).mpr (hsize.trans_eq (mul_comm _ _))) hk₀.le


/-- A quantitative lower bound on one multiplicative band. Here `r = n-1`
and `ι` indexes the `r-1` free exponents. No box count is assumed. -/
theorem band_le_C {r t : ℕ} {W : ℝ} (hr : r = Fintype.card ι + 1)
    (hr₂ : 2 ≤ r) (ht : 3 ≤ t) (hq : 0 < q)
    (hW : (8 : ℝ) ^ (8 * r * t) ≤ W) (hW' : W ≤ 8 ^ (8 * r * (t + 1)))
    (K : Finset ℕ) (hK : ∀ k ∈ K, k ∣ q ∧ W ^ 3 ≤ (k : ℝ) ^ 2 ∧ (k : ℝ) ≤ W ^ 2) :
    (t : ℝ) ^ Fintype.card ι / (49 * 8 ^ (r + 1)) / (3 * 2 ^ (r + 1)) *
      (∑ k ∈ K, ((q / k).totient : ℝ) / q) ≤ C (Option (Option ι)) q := by
  let X := fun k => smallProducts (Option ι) k (budget r k W)
  let V := fun k => q / k
  let L := (t : ℝ) ^ Fintype.card ι / (49 * 8 ^ (r + 1))
  have hw₀ : 0 < W := lt_of_lt_of_le (by positivity) hW
  have hdiv (k : ℕ) (hk : k ∈ K) : q = V k * k ∧ 2 ≤ k :=
    ⟨(Nat.div_mul_cancel (hK k hk).1).symm,
      (band_bounds hr₂ ht hW hW' (hK k hk).2.1 (hK k hk).2.2).1⟩
  have hX (k : ℕ) (hk : k ∈ K) (x : Option ι → ℕ) (hx : x ∈ X k) :
      Primitive x k ∧ (∀ i, 0 < x i ∧ x i ≤ k) ∧
      (k : ℝ) * ∏ i, (x i : ℝ) ≤ W ^ (Fintype.card (Option ι) + 1) := by
    obtain ⟨hs, hp⟩ := mem_filter.mp hx
    obtain ⟨hb, hprim⟩ := mem_sample.mp hs
    obtain ⟨hk₂, _, hb', _, _⟩ := band_bounds hr₂ ht hW hW' (hK k hk).2.1 (hK k hk).2.2
    refine ⟨hprim, hb, ?_⟩
    rw [Fintype.card_option, ← hr, mul_comm, ← le_div_iff₀ (by positivity : (0 : ℝ) < k)]
    exact le_trans (by exact_mod_cast hp : (∏ i, (x i : ℝ)) ≤ (8 : ℝ) ^ budget r k W)
      (budget_bracket hb').1
  have hsize (k : ℕ) (hk : k ∈ K) :
      L * W ^ (Fintype.card (Option ι) + 1) ≤ (X k).card * (k : ℝ) := by
    rw [Fintype.card_option, ← hr]
    exact budget_count hr hr₂ ht hW hW' (hK k hk).2.1 (hK k hk).2.2
  have h := blocks_le_C hq hw₀ K V X hdiv hX hsize
  rw [Fintype.card_option, ← hr] at h
  exact h


/-! ## The exact gcd distribution and the full lower estimate -/

/-- The probability that `log(gcd(q,t)) ≥ u` for a uniform integer `0 ≤ t < q`.
The residue zero is included. -/
noncomputable def gcdTail (q : ℕ) (u : ℝ) : ℝ :=
  ((range q).filter (fun t => u ≤ Real.log (Nat.gcd q t))).card / (q : ℝ)

noncomputable def divTail (q : ℕ) (u : ℝ) : Finset ℕ :=
  q.divisors.filter fun k => u ≤ Real.log k

theorem gcdTail_nonneg (q : ℕ) (u : ℝ) : 0 ≤ gcdTail q u := by
  unfold gcdTail
  positivity

theorem gcdTail_le_one (hq : 0 < q) (u : ℝ) : gcdTail q u ≤ 1 := by
  rw [gcdTail, div_le_one (by positivity)]
  exact Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (card_range q))

theorem gcdTail_eq_sum (hq : 0 < q) (u : ℝ) :
    gcdTail q u = ∑ k ∈ q.divisors with u ≤ Real.log (k : ℕ), ((q / k).totient : ℝ) / q := by
  let S := (range q).filter (fun t => u ≤ Real.log (Nat.gcd q t))
  have hmap : Set.MapsTo (Nat.gcd q) ↑S ↑(divTail q u) := by
    intro t ht
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left .., hq.ne'⟩,
      (mem_filter.mp ht).2⟩
  have hc : S.card = ∑ k ∈ divTail q u, (q / k).totient := by
    rw [card_eq_sum_card_fiberwise hmap]
    apply sum_congr rfl
    intro k hk
    obtain ⟨hd, hl⟩ := mem_filter.mp hk
    rw [Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd)]
    congr 1
    ext t
    simp only [S, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hl⟩, h.2⟩⟩
  change (S.card : ℝ) / q = ∑ k ∈ divTail q u, ((q / k).totient : ℝ) / q
  rw [hc, Nat.cast_sum]
  simp_rw [div_eq_mul_inv, sum_mul]

theorem gcdTail_split (hq : 0 < q) {u v : ℝ} (huv : u ≤ v) :
    gcdTail q u =
      (∑ k ∈ divTail q u with Real.log (k : ℕ) < v, ((q / k).totient : ℝ) / q) + gcdTail q v := by
  have hs : ((divTail q u).filter fun k : ℕ => ¬ Real.log k < v) = divTail q v := by
    ext k
    simp only [divTail, mem_filter, not_lt]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, huv.trans h.2⟩, h.2⟩⟩
  rw [gcdTail_eq_sum hq u, gcdTail_eq_sum hq v]
  have hh := sum_filter_add_sum_filter_not (divTail q u) (fun k => Real.log k < v)
    (fun k => ((q / k).totient : ℝ) / q)
  rw [hs] at hh
  exact hh.symm

theorem gcdTail_zero (hq : 0 < q) {u : ℝ} (hu : Real.log q < u) :
    gcdTail q u = 0 := by
  have h : divTail q u = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro k hk
    have hl : k ≤ q := Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hk)
    have hp := Nat.pos_of_mem_divisors hk
    exact (lt_of_le_of_lt (Real.log_le_log (by positivity) (by exact_mod_cast hl :
      (k : ℝ) ≤ q)) hu).not_ge
  rw [gcdTail_eq_sum hq u]
  change (∑ k ∈ divTail q u, ((q / k).totient : ℝ) / q) = 0
  rw [h, sum_empty]

noncomputable def stepScale (r : ℕ) : ℝ := 12 * r * Real.log 8

theorem stepScale_pos {r : ℕ} (hr : 2 ≤ r) : 0 < stepScale r := by
  have hr' : 0 < r := by omega
  have : 0 < Real.log 8 := Real.log_pos (by norm_num)
  unfold stepScale
  positivity

/-- Select the mesh from the left endpoint of a band of logarithmic width `u/3`. -/
theorem choose_scale {r : ℕ} {u : ℝ} (hr : 2 ≤ r) (hu : 3 * stepScale r ≤ u) :
    ∃ t : ℕ, 3 ≤ t ∧ u ≤ 3 * stepScale r * t ∧
      (8 : ℝ) ^ (8 * r * t) ≤ Real.exp (2 * u / 3) ∧
      Real.exp (2 * u / 3) ≤ 8 ^ (8 * r * (t + 1)) := by
  let t := ⌊u / stepScale r⌋₊
  have hs := stepScale_pos hr
  have hu₀ : 0 < u := by linarith
  have ht : 3 ≤ t := (Nat.le_floor_iff (by positivity : 0 ≤ u / stepScale r)).mpr
    ((le_div_iff₀ hs).mpr (by norm_num; exact hu))
  have h₁ : (t : ℝ) * stepScale r ≤ u :=
    (le_div_iff₀ hs).mp (Nat.floor_le (by positivity))
  have h₂ : u < ((t : ℝ) + 1) * stepScale r :=
    (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)
  have ht' : (3 : ℝ) ≤ t := by exact_mod_cast ht
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · nlinarith
  · rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_pow, Real.log_exp]
    push_cast
    unfold stepScale at h₁
    linarith
  · rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp, Real.log_pow]
    push_cast
    unfold stepScale at h₂
    linarith


end GrossCrossings.Directional.FrobeniusWitness
