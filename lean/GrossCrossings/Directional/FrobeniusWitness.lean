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


end GrossCrossings.Directional.FrobeniusWitness
