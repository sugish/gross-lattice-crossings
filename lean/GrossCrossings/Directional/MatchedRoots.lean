import GrossCrossings.Directional.ReturnArithmetic

/-!
# Matched roots over a prime power

The integer coordinates x,y can be the linear coordinates of two
different binary blocks. The common root condition acts on one pair at
a time. The determinant and bilinear congruences compare any two pairs
in the same class.
-/

namespace GrossCrossings.Directional.MatchedRoots

variable {p A B r x y x' y' : ℤ} {l k n : ℕ}

/-- The class of pairs with a fixed linear relation after removing
the common power. The coordinates may have additional divisibility. -/
structure Line (p : ℤ) (l k : ℕ) (r x y : ℤ) : Prop where
  left : p^k ∣ x
  right : p^k ∣ y
  slope : x ≡ r*y [ZMOD p^(l-k)]

/-- Two pairs on a common line have zero determinant at the original
modulus. This does not use primality, oddness, or the root equation. -/
theorem Line.det (a : Line p l k r x y) (b : Line p l k r x' y') (hk : k ≤ l) :
    p^l ∣ x*y' - x'*y := by
  have h₁ := mul_dvd_mul (Int.modEq_iff_dvd.mp a.slope.symm) b.right
  have h₂ := mul_dvd_mul (Int.modEq_iff_dvd.mp b.slope.symm) a.right
  have h := dvd_sub h₁ h₂
  rw [← pow_add, Nat.sub_add_cancel hk] at h
  rw [show x*y' - x'*y = (x-r*y)*y' - (x'-r*y')*y by ring]
  exact h

/-- The mixed product of two solutions on a matched line satisfies
the original congruence. The weaker root modulus suffices. -/
theorem Line.mixed (a : Line p l k r x y) (b : Line p l k r x' y')
    (hk : 2*k ≤ l) (hr : B*r^2 ≡ A [ZMOD p^(l-2*k)]) :
    B*x*x' ≡ A*y*y' [ZMOD p^l] := by
  have hk' : k ≤ l := by omega
  have h₁ := mul_dvd_mul (Int.modEq_iff_dvd.mp a.slope) b.left
  have h₂ := mul_dvd_mul (Int.modEq_iff_dvd.mp b.slope) a.right
  have h₃ := mul_dvd_mul (Int.modEq_iff_dvd.mp hr) (mul_dvd_mul a.right b.right)
  rw [← pow_add, Nat.sub_add_cancel hk'] at h₁ h₂
  rw [← pow_add, ← pow_add, ← two_mul, Nat.sub_add_cancel hk] at h₃
  rw [Int.modEq_iff_dvd]
  rw [show A*y*y' - B*x*x' = B*((r*y-x)*x') +
    B*r*((r*y'-x')*y) + (A-B*r^2)*(y*y') by ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right h₁ B)
    (dvd_mul_of_dvd_right h₂ (B*r))) h₃

theorem Line.square (a : Line p l k r x y) (hk : 2*k ≤ l)
    (hr : B*r^2 ≡ A [ZMOD p^(l-2*k)]) :
    B*x^2 ≡ A*y^2 [ZMOD p^l] := by
  simpa only [sq, mul_assoc] using a.mixed a hk hr

private theorem cancel_pow {a b : ℤ} (hp : Prime p) (ha : ¬p ∣ a)
    (h : p^n ∣ a*b) : p^n ∣ b := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at h ⊢
    have hb : p ∣ b := (hp.dvd_or_dvd ((dvd_mul_right p (p^n)).trans h)).resolve_left ha
    obtain ⟨c, rfl⟩ := hb
    rw [mul_left_comm] at h
    exact mul_dvd_mul_left _ (ih ((mul_dvd_mul_iff_left hp.ne_zero).mp h))

/-- At an odd prime, two equal squares with the first coordinate a
unit must differ only by a sign. -/
theorem square_sign (hp : Prime p) (ho : ¬p ∣ 2) (hx : ¬p ∣ x)
    (h : x^2 ≡ y^2 [ZMOD p^n]) :
    x ≡ y [ZMOD p^n] ∨ x ≡ -y [ZMOD p^n] := by
  have hd := Int.modEq_iff_dvd.mp h.symm
  rw [sq_sub_sq] at hd
  by_cases hm : p ∣ x-y
  · have hplus : ¬p ∣ x+y := by
      intro he
      have htwo : p ∣ 2*x := by
        rw [show 2*x = (x-y)+(x+y) by ring]
        exact dvd_add hm he
      exact hx ((hp.dvd_or_dvd htwo).resolve_left ho)
    exact Or.inl (Int.modEq_iff_dvd.mpr (cancel_pow hp hplus hd)).symm
  · right
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, sub_neg_eq_add]
    rw [mul_comm] at hd
    exact cancel_pow hp hm hd

/-- Remove a common power from each coordinate of a quadratic congruence. -/
theorem strip (h0 : p ≠ 0) (hk : 2*k ≤ l)
    (h : B*(p^k*x)^2 ≡ A*(p^k*y)^2 [ZMOD p^l]) :
    B*x^2 ≡ A*y^2 [ZMOD p^(l-2*k)] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  apply (mul_dvd_mul_iff_left (pow_ne_zero (2*k) h0)).mp
  rw [← pow_add, Nat.add_sub_of_le hk, show p^(2*k)*(A*y^2-B*x^2) =
    A*(p^k*y)^2 - B*(p^k*x)^2 by rw [mul_comm 2 k, pow_mul]; ring]
  exact h

private theorem scale_line (hk : 2*k ≤ l) (h : x ≡ r*y [ZMOD p^(l-2*k)]) :
    Line p l k r (p^k*x) (p^k*y) := by
  refine ⟨dvd_mul_right _ _, dvd_mul_right _ _, ?_⟩
  rw [Int.modEq_iff_dvd, mul_left_comm r, ← mul_sub,
    show l-k = k+(l-2*k) by omega, pow_add]
  exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp h)

/-- After stripping the common power, a fixed root splits all solutions
with first coordinate a unit into at most two linear classes. -/
theorem split (hp : Prime p) (ho : ¬p ∣ 2) (hk : 2*k ≤ l)
    (hb : ¬p ∣ B) (hx : ¬p ∣ x)
    (hr : B*r^2 ≡ A [ZMOD p^(l-2*k)])
    (h : B*(p^k*x)^2 ≡ A*(p^k*y)^2 [ZMOD p^l]) :
    Line p l k r (p^k*x) (p^k*y) ∨ Line p l k (-r) (p^k*x) (p^k*y) := by
  have hs := strip hp.ne_zero hk h
  have hm := hs.trans (hr.symm.mul_right (y^2))
  have he : x^2 ≡ (r*y)^2 [ZMOD p^(l-2*k)] := by
    rw [Int.modEq_iff_dvd]
    apply cancel_pow hp hb
    rw [mul_pow, mul_sub, ← mul_assoc]
    exact Int.modEq_iff_dvd.mp hm
  rcases square_sign hp ho hx he with hr' | hr'
  · exact Or.inl (scale_line hk hr')
  · rw [← neg_mul] at hr'
    exact Or.inr (scale_line hk hr')

private theorem unit_pair (hp : Prime p) (hy : ¬p ∣ y) : IsCoprime p y := by
  have hg : IsUnit (p.gcd y : ℤ) := by
    obtain ⟨t, ht⟩ := Int.gcd_dvd_left p y
    rcases hp.irreducible.isUnit_or_isUnit ht with h | h
    · exact h
    · obtain ⟨s, hs⟩ := h.dvd (a := 1)
      have hd : p ∣ (p.gcd y : ℤ) := by
        refine ⟨s, ?_⟩
        calc
          (p.gcd y : ℤ) = p.gcd y * (t*s) := by rw [← hs, mul_one]
          _ = p*s := by rw [← mul_assoc, ← ht]
      exact (hy (hd.trans (Int.gcd_dvd_right p y))).elim
  obtain ⟨z, hz⟩ := hg.dvd (a := 1)
  rw [Int.gcd_eq_gcd_ab] at hz
  exact ⟨z*p.gcdA y, z*p.gcdB y, by linarith only [hz]⟩

/-- A single solution with unit second coordinate supplies a root
for all the solutions at this precision. -/
theorem exists_root (hp : Prime p) (hy : ¬p ∣ y)
    (h : B*x^2 ≡ A*y^2 [ZMOD p^n]) :
    ∃ r : ℤ, B*r^2 ≡ A [ZMOD p^n] := by
  have hpy : IsCoprime (p^n) y := (unit_pair hp hy).pow_left
  obtain ⟨u, v, huv⟩ := hpy
  have hx : x*v*y ≡ x [ZMOD p^n] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨x*u, by linarith only [congrArg (fun t => x*t) huv]⟩
  have he := ((hx.pow 2).mul_left B).trans h
  refine ⟨x*v, ?_⟩
  rw [Int.modEq_iff_dvd]
  apply cancel_pow hp (show ¬p ∣ y^2 from fun hd => hy (hp.dvd_of_dvd_pow hd))
  rw [mul_sub, mul_comm _ A, mul_comm (y^2) _, mul_assoc B, ← mul_pow]
  exact Int.modEq_iff_dvd.mp he

/-- For unit coefficients and positive precision, either both coordinates
are divisible by p or neither is. -/
theorem same_unit (hp : Prime p) (ha : ¬p ∣ A) (hb : ¬p ∣ B)
    (hl : 0 < l) (h : B*x^2 ≡ A*y^2 [ZMOD p^l]) : p ∣ x ↔ p ∣ y := by
  have h₁ := (show p ∣ p^l by simpa using pow_dvd_pow p hl)
    |>.trans (Int.modEq_iff_dvd.mp h)
  constructor
  · intro hx
    have hx' := dvd_mul_of_dvd_right (dvd_pow hx (show 2 ≠ 0 by decide)) B
    exact hp.dvd_of_dvd_pow ((hp.dvd_or_dvd (by
      simpa only [sub_add_cancel] using dvd_add h₁ hx' : p ∣ A*y^2)).resolve_left ha)
  · intro hy
    have hy' := dvd_mul_of_dvd_right (dvd_pow hy (show 2 ≠ 0 by decide)) A
    exact hp.dvd_of_dvd_pow ((hp.dvd_or_dvd (by
      simpa only [sub_sub_cancel] using dvd_sub hy' h₁ : p ∣ B*x^2)).resolve_left hb)

def Central (p : ℤ) (l : ℕ) (x y : ℤ) : Prop :=
  p^((l+1)/2) ∣ x ∧ p^((l+1)/2) ∣ y

theorem descent (hp : Prime p) (ha : ¬p ∣ A) (hb : ¬p ∣ B)
    (h : B*x^2 ≡ A*y^2 [ZMOD p^l]) :
    Central p l x y ∨
    ∃ k : ℕ, 2*k < l ∧ ∃ X Y : ℤ, x = p^k*X ∧ y = p^k*Y ∧ ¬p ∣ X ∧ ¬p ∣ Y := by
  induction l using Nat.strong_induction_on generalizing x y with
  | h l ih =>
    by_cases hl : l = 0
    · left
      simp [Central, hl]
    have hu := same_unit hp ha hb (show 0 < l by omega) h
    by_cases hx : p ∣ x
    · have hy := hu.mp hx
      by_cases h₂ : l = 1
      · left
        simpa [Central, h₂] using And.intro hx hy
      obtain ⟨X, rfl⟩ := hx
      obtain ⟨Y, rfl⟩ := hy
      have hr : B*X^2 ≡ A*Y^2 [ZMOD p^(l-2)] := by
        simpa using strip (k := 1) (x := X) (y := Y) (B := B) (A := A) hp.ne_zero
          (show 2*1 ≤ l by omega) (by simpa using h)
      rcases ih (l-2) (by omega) hr with hc | ⟨j, hj, x₀, y₀, h₁, h₂, hx₀, hy₀⟩
      · left
        unfold Central at hc ⊢
        rw [show (l+1)/2 = (l-2+1)/2+1 by omega, pow_succ']
        exact ⟨mul_dvd_mul_left _ hc.1, mul_dvd_mul_left _ hc.2⟩
      · right
        refine ⟨j+1, by omega, x₀, y₀, ?_, ?_, hx₀, hy₀⟩
        · rw [pow_succ', h₁, mul_assoc]
        · rw [pow_succ', h₂, mul_assoc]
    · exact Or.inr ⟨0, by omega, x, y, by simp, by simp, hx, fun hy => hx (hu.mpr hy)⟩

private theorem central_product (hx : p^((l+1)/2) ∣ x) (hy : p^((l+1)/2) ∣ y) :
    p^l ∣ x*y := by
  have h := mul_dvd_mul hx hy
  rw [← pow_add] at h
  exact (pow_dvd_pow p (by omega)).trans h

theorem Central.det (a : Central p l x y) (b : Central p l x' y') :
    p^l ∣ x*y' - x'*y :=
  dvd_sub (central_product a.1 b.2) (central_product b.1 a.2)

theorem Central.mixed (a : Central p l x y) (b : Central p l x' y') (A B : ℤ) :
    B*x*x' ≡ A*y*y' [ZMOD p^l] := by
  rw [Int.modEq_iff_dvd, mul_assoc, mul_assoc]
  exact dvd_sub (dvd_mul_of_dvd_right (central_product a.2 b.2) A)
    (dvd_mul_of_dvd_right (central_product a.1 b.1) B)

/-- Pick one slope per modulus, independently of the input point.
An explicit root test in the description rules out the fallback value
at precisions with no root. -/
noncomputable def root (p B A : ℤ) (n : ℕ) : ℤ := by
  classical
  exact if h : ∃ r : ℤ, B*r^2 ≡ A [ZMOD p^n] then h.choose else 0

theorem root_spec (h : ∃ r : ℤ, B*r^2 ≡ A [ZMOD p^n]) :
    B*(root p B A n)^2 ≡ A [ZMOD p^n] := by
  unfold root
  rw [dif_pos h]
  exact h.choose_spec

/-- Exact cover by the central class and up to two linear classes
for each k with 2k < l. The cover need not be disjoint.
Only the implication from left to right requires an odd prime and
unit coefficients. -/
theorem cover (hp : Prime p) (ho : ¬p ∣ 2) (ha : ¬p ∣ A) (hb : ¬p ∣ B) :
    B*x^2 ≡ A*y^2 [ZMOD p^l] ↔
    Central p l x y ∨ ∃ k : ℕ, 2*k < l ∧
      let r := root p B A (l-2*k)
      B*r^2 ≡ A [ZMOD p^(l-2*k)] ∧
        (Line p l k r x y ∨ Line p l k (-r) x y) := by
  constructor
  · intro h
    rcases descent hp ha hb h with hc | ⟨j, hj, X, Y, rfl, rfl, hX, hY⟩
    · exact Or.inl hc
    have hr := root_spec (exists_root hp hY (strip hp.ne_zero hj.le h))
    exact Or.inr ⟨j, hj, hr, split hp ho hj.le hb hX hr h⟩
  · rintro (hc | ⟨j, hj, hr, hl⟩)
    · simpa only [sq, mul_assoc] using hc.mixed hc A B
    rcases hl with hl | hl
    · exact hl.square hj.le hr
    · exact hl.square hj.le (by rwa [neg_sq])

open GrossCrossings.Directional.ReturnArithmetic

/-- A binary block and a reference vector, written in the notation
of ReturnArithmetic. -/
structure Block where
  a : ℤ
  b : ℤ
  u : ℤ
  i : ℤ
  j : ℤ

namespace Block

def det (C : Block) := minor C.a C.b C.u

def value (C : Block) := form C.a C.b C.u C.i C.j

def coord (C : Block) (v : ℤ × ℤ) := pairing C.a C.b C.u C.i C.j v.1 v.2

def polar (C : Block) (v v' : ℤ × ℤ) :=
  pairing C.a C.b C.u v.1 v.2 v'.1 v'.2

def norm (C : Block) (v : ℤ × ℤ) := form C.a C.b C.u v.1 v.2

theorem polar_self (C : Block) (v : ℤ × ℤ) :
    C.polar v v = C.norm v := by
  unfold polar norm pairing form
  ring

theorem mixed_gram (C : Block) (v v' : ℤ × ℤ) :
    C.value * C.polar v v' = C.coord v * C.coord v' +
      C.det * ((C.i*v.2 - C.j*v.1) * (C.i*v'.2 - C.j*v'.1)) := by
  unfold value polar coord det form pairing minor
  ring

theorem reduce (C : Block) (hd : p^l ∣ C.det) (v v' : ℤ × ℤ) :
    C.value * C.polar v v' ≡ C.coord v * C.coord v' [ZMOD p^l] := by
  rw [mixed_gram]
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd, add_sub_cancel_left]
  exact dvd_mul_of_dvd_left hd _

variable {C E : Block}

/-- For two blocks whose determinants share the modulus, the mixed
form congruence is exactly the mixed product test on coordinates. -/
theorem polar_iff (hp : Prime p) (hc : p^l ∣ C.det) (he : p^l ∣ E.det)
    (hC : ¬p ∣ C.value) (hE : ¬p ∣ E.value) (v v' w w' : ℤ × ℤ) :
    C.polar v v' ≡ E.polar w w' [ZMOD p^l] ↔
    E.value * C.coord v * C.coord v' ≡ C.value * E.coord w * E.coord w' [ZMOD p^l] := by
  have hv : C.value*E.value * C.polar v v' ≡ E.value*C.coord v*C.coord v' [ZMOD p^l] := by
    rw [mul_comm C.value E.value, mul_assoc, mul_assoc]
    exact (C.reduce hc v v').mul_left E.value
  have hw : C.value*E.value * E.polar w w' ≡ C.value*E.coord w*E.coord w' [ZMOD p^l] := by
    rw [mul_assoc, mul_assoc]
    exact (E.reduce he w w').mul_left C.value
  constructor
  · intro h
    exact hv.symm.trans ((h.mul_left (C.value*E.value)).trans hw)
  · intro h
    have hmul := Int.modEq_iff_dvd.mp (hv.trans (h.trans hw.symm))
    rw [← mul_sub] at hmul
    exact Int.modEq_iff_dvd.mpr (cancel_pow hp (fun hd => (hp.dvd_or_dvd hd).elim hC hE) hmul)

/-- This identifies the square congruence in cover with equality of
the original quadratic values modulo a shared prime power. -/
theorem norm_iff (hp : Prime p) (hc : p^l ∣ C.det) (he : p^l ∣ E.det)
    (hC : ¬p ∣ C.value) (hE : ¬p ∣ E.value) (v w : ℤ × ℤ) :
    C.norm v ≡ E.norm w [ZMOD p^l] ↔
    E.value * C.coord v ^2 ≡ C.value * E.coord w ^2 [ZMOD p^l] := by
  simpa only [sq, mul_assoc, polar_self] using polar_iff hp hc he hC hE v v w w

end Block

/-- One central label and two signs for each possible stripped power. -/
abbrev Label (l : ℕ) := Option (Fin ((l+1)/2) × Bool)

/-- Labels with no root at their precision have empty fibers. -/
def Fiber (p B A : ℤ) (l : ℕ) (label : Label l) (x y : ℤ) : Prop :=
  match label with
  | none => Central p l x y
  | some (k, sign) =>
    let r := root p B A (l-2*k.val)
    B*r^2 ≡ A [ZMOD p^(l-2*k.val)] ∧
      Line p l k.val (if sign then r else -r) x y

theorem fiber_cover (hp : Prime p) (ho : ¬p ∣ 2) (ha : ¬p ∣ A) (hb : ¬p ∣ B) :
    B*x^2 ≡ A*y^2 [ZMOD p^l] ↔ ∃ label : Label l, Fiber p B A l label x y := by
  rw [cover hp ho ha hb]
  constructor
  · rintro (hc | ⟨j, hj, hr, h | h⟩)
    · exact ⟨none, hc⟩
    · exact ⟨some (⟨j, by omega⟩, true), hr, h⟩
    · exact ⟨some (⟨j, by omega⟩, false), hr, h⟩
  · rintro ⟨_ | ⟨j, sign⟩, h⟩
    · exact Or.inl h
    · have hj := j.isLt
      right
      refine ⟨j.val, by omega, ?_⟩
      cases sign with
      | false => exact ⟨h.1, Or.inr h.2⟩
      | true => exact ⟨h.1, Or.inl h.2⟩

theorem fiber_pair {label : Label l}
    (a : Fiber p B A l label x y) (b : Fiber p B A l label x' y') :
    p^l ∣ x*y' - x'*y ∧ B*x*x' ≡ A*y*y' [ZMOD p^l] := by
  rcases label with _ | ⟨j, sign⟩
  · exact ⟨Central.det a b, Central.mixed a b A B⟩
  · have hj := j.isLt
    cases sign with
    | false => exact ⟨a.2.det b.2 (by omega), a.2.mixed b.2 (by omega) (by
        simp only [Bool.false_eq_true, ↓reduceIte, neg_sq]
        exact a.1)⟩
    | true => exact ⟨a.2.det b.2 (by omega), a.2.mixed b.2 (by omega) a.1⟩

namespace Block

variable {C E : Block}

def matched (p : ℤ) (l : ℕ) (C E : Block) (label : Label l) (v w : ℤ × ℤ) : Prop :=
  Fiber p E.value C.value l label (C.coord v) (E.coord w)

/-- An exact finite cover of the four-dimensional congruence. -/
theorem matched_cover (hp : Prime p) (ho : ¬p ∣ 2)
    (hc : p^l ∣ C.det) (he : p^l ∣ E.det)
    (hC : ¬p ∣ C.value) (hE : ¬p ∣ E.value) (v w : ℤ × ℤ) :
    C.norm v ≡ E.norm w [ZMOD p^l] ↔ ∃ label : Label l, matched p l C E label v w :=
  (norm_iff hp hc he hC hE v w).trans (fiber_cover hp ho hC hE)

/-- For arbitrary points in one fiber the coordinate determinant
vanishes and the actual bilinear forms agree at the full modulus. -/
theorem matched_pair (hp : Prime p) (hc : p^l ∣ C.det) (he : p^l ∣ E.det)
    (hC : ¬p ∣ C.value) (hE : ¬p ∣ E.value)
    {label : Label l} {v w v' w' : ℤ × ℤ}
    (a : matched p l C E label v w) (b : matched p l C E label v' w') :
    p^l ∣ C.coord v * E.coord w' - C.coord v' * E.coord w ∧
    C.polar v v' ≡ E.polar w w' [ZMOD p^l] := by
  have h := fiber_pair a b
  exact ⟨h.1, (polar_iff hp hc he hC hE v v' w w').mpr h.2⟩

end Block

end GrossCrossings.Directional.MatchedRoots
