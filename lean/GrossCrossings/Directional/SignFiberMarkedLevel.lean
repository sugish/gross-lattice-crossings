import GrossCrossings.Directional.SignFiberLevelFrame

/-!
# The smaller principal level for marked Gross tests

This proves the finite congruence in §2 of `poisson-mark-level.md`.
The determinant and marked column have different moduli. In content four
we lift −1/2 modulo odd k to the integer k / 2 rounded down. No inverse
of two in the ring of profinite integers is required.
-/

namespace GrossCrossings.Directional.SignFiberMarkedLevel

open GrossCrossings.Directional.SignFiberLevel
open GrossCrossings.Directional.SignFiberLevelIndex
open GrossCrossings.Directional.SignFiberLevelFrame

section Column

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- With k = sr, the lift a in content four satisfies 2a+1 = k. -/
def column (four : Bool) (a : R) : Fin 2 → R :=
  if four then ![a, 1] else ![0, 1]

/-- The factor q left after dividing the input level by det C. -/
def factor (four : Bool) (r : R) : R := if four then r else 2*r

def order (four : Bool) (k : R) : R := if four then k else 2*k

theorem column_factor (four : Bool) (a s r : R) (ha : four = true → 2*a+1 = s*r) :
    ∃ w : Fin 2 → R, factor four r • (frame four s).mulVec (column four a) =
      order four (s*r) • w := by
  cases four
  · refine ⟨![-2, 0], ?_⟩
    funext i
    fin_cases i <;>
      simp [factor, column, frame, P, order]
    ring
  · refine ⟨![-1, r], ?_⟩
    funext i
    fin_cases i
    · simp [factor, column, frame, order]
      ring
    · rw [← ha rfl]
      simp [factor, column, frame, order]
      ring

/-- The finite data needed to evaluate the square condition and every marked label. -/
def data (f : R →+* S) (g : R →+* T) (v : Fin 2 → R) (B : (Mat R)ˣ) :
    S × (Fin 2 → T) := (f (B : Mat R).det, fun i => g ((B : Mat R).mulVec v i))

theorem transfer_column (f : R →+* S) (g : R →+* T) (C : Mat R) (q n : R)
    (v w : Fin 2 → R) (hv : q • C.mulVec v = n • w) (hf : f (C.det*q) = 0) (hg : g n = 0)
    (u : (Mat R)ˣ) (hu : AtLevel (C.det*q) u) :
    ∃ h : (Mat R)ˣ, (u : Mat R) * C = C * (h : Mat R) ∧
      ∀ B, data f g v (B*h) = data f g v B := by
  obtain ⟨X, hX⟩ := (atLevel_iff _ _).mp hu
  have hm : IsUnit (transported C X q) := by
    rw [Matrix.isUnit_iff_isUnit_det, transported_det, ← hX,
      ← Matrix.isUnit_iff_isUnit_det]
    exact u.isUnit
  refine ⟨hm.unit, ?_, ?_⟩
  · rw [hX]
    exact intertwine C X q
  have hd : f (transported C X q).det = 1 := by
    rw [transported_det, ← hX, RingHom.map_det]
    have he : f.mapMatrix (u : Mat R) = 1 := by
      rw [hX, map_add, map_one]
      have hz : f.mapMatrix ((C.det*q) • X) = 0 := by
        ext i j
        change f (C.det*q * X i j) = 0
        rw [map_mul, hf, zero_mul]
      rw [hz, add_zero]
    rw [he, Matrix.det_one]
  have hc : (transported C X q).mulVec v = v + n • (C.adjugate * X).mulVec w := by
    rw [transported, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, hv, Matrix.mulVec_smul]
  intro B
  apply Prod.ext
  · change f ((B : Mat R) * transported C X q).det = f (B : Mat R).det
    rw [Matrix.det_mul, map_mul, hd, mul_one]
  · funext i
    change g (((B : Mat R) * transported C X q).mulVec v i) = g ((B : Mat R).mulVec v i)
    rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, map_add, map_mul, hg, zero_mul, add_zero]

end Column

section Marked

def N (four : Bool) (k : ℕ) := if four then k else 2*k
def L (four : Bool) (k : ℕ) := if four then k else 4*k
def Q (four : Bool) (k : ℕ) := if four then 2*k else 4*k

abbrev Data (four : Bool) (k : ℕ) := Residue (L four k) × (Fin 2 → Residue (N four k))

noncomputable def mark (four : Bool) (k : ℕ) (B : (Mat Integral)ˣ) : Data four k :=
  data (reduce (L four k)) (reduce (N four k)) (column four ((k / 2 : ℕ) : Integral)) B

/-- Preserves both residues for every initial finite basis B. The statement
requires only s ∣ k and the oddness of k in the second content. -/
theorem marked_transfer (four : Bool) {s k : ℕ} (hk : 0 < k) (hs : s ∣ k)
    (ho : four = true → Odd k) (u : (Mat Integral)ˣ) (hu : AtLevel (Q four k : Integral) u) :
    ∃ h : (Mat Integral)ˣ,
      (u : Mat Integral) * frame four (s : Integral) = frame four (s : Integral) * (h : Mat Integral) ∧
      ∀ B, mark four k (B*h) = mark four k B := by
  let r : Integral := ((k / s : ℕ) : Integral)
  have hr : (s : Integral) * r = k := by
    unfold r
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hs]
  have ha : four = true → 2*((k / 2 : ℕ) : Integral)+1 = (s : Integral)*r := by
    intro h
    rw [hr]
    simpa using congrArg (Nat.cast : ℕ → Integral) (Nat.two_mul_div_two_add_one_of_odd (ho h))
  obtain ⟨w, hw⟩ := column_factor four ((k / 2 : ℕ) : Integral) s r ha
  have hQ : (frame four (s : Integral)).det * factor four r = (Q four k : Integral) := by
    rw [det_frame]
    cases four <;> simp [factor, Q] <;> rw [← hr] <;> ring
  have hL : L four k ≠ 0 := by
    cases four <;> simp [L, hk.ne']
  have hN : N four k ≠ 0 := by
    cases four <;> simp [N, hk.ne']
  apply transfer_column (reduce (L four k)) (reduce (N four k)) _ _ _ _ _ hw
  · rw [hQ, reduce_zero _ hL]
    cases four <;> simp [L, Q]
  · rw [hr, reduce_zero _ hN]
    cases four <;> simp [N, order]
  · rwa [hQ]

end Marked

section Test

variable {X Y : Type*}

/-- On each integral orbit the statistic depends only on the determinant
residue and the marked column, with an arbitrary choice of initial basis.
The function T may include the square test, all roots and a label average. -/
def UsesMark (four : Bool) (k : ℕ) (act : X → (Mat Adeles)ˣ → X) (Φ : X → Y) : Prop :=
  ∀ x, ∃ (B : (Mat Integral)ˣ) (T : Data four k → Y),
    ∀ h, Φ (act x (ambient integralMap h)) = T (mark four k (B*h))

theorem marked_level (four : Bool) {s k : ℕ} (hk : 0 < k) (hs : s ∣ k)
    (hs0 : s ≠ 0) (ho : four = true → Odd k)
    (act : X → (Mat Adeles)ˣ → X) (h1 : ∀ x, act x 1 = x)
    (hact : ∀ x a b, act (act x a) b = act x (a * b))
    (Φ : X → Y) (hΦ : UsesMark four k act Φ) :
    principal (Q four k) ≤
      stabilizer integralMap act h1 hact (fun x => Φ (act x (adelicFrame four s hs0))) := by
  intro u hu x
  have hQ : Q four k ≠ 0 := by cases four <;> simp [Q, hk.ne']
  obtain ⟨h, he, hmark⟩ := marked_transfer four hk hs ho u ((principal_mem _ hQ u).mp hu)
  have ht : ambient integralMap u * adelicFrame four s hs0 =
      adelicFrame four s hs0 * ambient integralMap h := by
    apply Units.ext
    change integralMap.mapMatrix (u : Mat Integral) * (adelicFrame four s hs0 : Mat Adeles) =
      (adelicFrame four s hs0 : Mat Adeles) * integralMap.mapMatrix (h : Mat Integral)
    rw [adelicFrame_scale, Matrix.mul_smul, Matrix.smul_mul, ← map_mul, he, map_mul]
  obtain ⟨B, T, hT⟩ := hΦ (act x (adelicFrame four s hs0))
  change Φ (act (act x (ambient integralMap u)) (adelicFrame four s hs0)) =
    Φ (act x (adelicFrame four s hs0))
  rw [hact, ht, ← hact, hT, hmark]
  simpa [h1] using (hT 1).symm

/-- The marked level gives the fourth power of k in the index without
a squarefree hypothesis. This controls the finite index factor only. -/
theorem marked_cost (four : Bool) {s k : ℕ} (hk : 0 < k) (hs : s ∣ k)
    (hs0 : s ≠ 0) (ho : four = true → Odd k) {β : ℝ} (hβ : 0 ≤ β)
    (act : X → (Mat Adeles)ˣ → X) (h1 : ∀ x, act x 1 = x)
    (hact : ∀ x a b, act (act x a) b = act x (a * b))
    (Φ : X → Y) (hΦ : UsesMark four k act Φ) :
    let H := stabilizer integralMap act h1 hact (fun x => Φ (act x (adelicFrame four s hs0)))
    0 < H.index ∧ H.index ≤ (Q four k)^4 ∧
      (H.index : ℝ)^β ≤ (Q four k : ℝ)^(4*β) ∧
      (H.index : ℝ)^β ≤ (4 : ℝ)^(4*β) * (k : ℝ)^(4*β) := by
  have hQ : Q four k ≠ 0 := by cases four <;> simp [Q, hk.ne']
  have hm := marked_level four hk hs hs0 ho act h1 hact Φ hΦ
  let H := stabilizer integralMap act h1 hact (fun x => Φ (act x (adelicFrame four s hs0)))
  obtain ⟨hpos, hle⟩ := stabilizer_index _ hQ H hm
  have hr : (H.index : ℝ)^β ≤ (Q four k : ℝ)^(4*β) := by
    have hr' : (H.index : ℝ) ≤ (Q four k : ℝ)^4 := by exact_mod_cast hle
    refine (Real.rpow_le_rpow (by positivity) hr' hβ).trans_eq ?_
    simpa using (Real.rpow_natCast_mul (Nat.cast_nonneg (α := ℝ) (Q four k)) 4 β).symm
  refine ⟨hpos, hle, hr, hr.trans ?_⟩
  rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg k)]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  have h : Q four k ≤ 4*k := by
    cases four
    · exact le_rfl
    · exact Nat.mul_le_mul_right k (by decide : 2 ≤ 4)
  exact_mod_cast h

end Test

end GrossCrossings.Directional.SignFiberMarkedLevel
