import GrossCrossings.Directional.PlaneLocal
import GrossCrossings.Directional.PlanePigeonhole

/-!
# Enlarging a small plane when the sign at 31 is positive

An arbitrary reduced plane representing 23 modulo 24 is enough here.
Lift a simple root of a z² + 2 b z + c to modulus 31². The new plane
has the same determinant, and represents 31² times every old norm.
After centering its pairing the leading coefficient is its minimum.
No class count or small representative in a prime progression is used.
-/

namespace GrossCrossings.Directional

private theorem two31 : (2 : ZMod 31) ≠ 0 := by decide

variable [Fact (Nat.Prime 31)]

/-- This works also when the leading coefficient is zero modulo 31. -/
private theorem simple_root31 {a b c r : ZMod 31}
    (hr : r * r = b * b - a * c) (hn : r ≠ 0) :
    ∃ z : ZMod 31, a * z ^ 2 + 2 * b * z + c = 0 ∧ 2 * (a * z + b) ≠ 0 := by
  have h2 : (2 : ZMod 31) ≠ 0 := two31
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := by
      intro hb
      exact mul_ne_zero hn hn (by simpa [hb] using hr)
    refine ⟨-c / (2 * b), ?_, ?_⟩
    · rw [zero_mul, zero_add, mul_div_cancel₀ _ (mul_ne_zero h2 hb), neg_add_cancel]
    · rw [zero_mul, zero_add]
      exact mul_ne_zero h2 hb
  let z := (r - b) / a
  have hz : a * z + b = r := by
    unfold z
    rw [mul_div_cancel₀ _ ha, sub_add_cancel]
  refine ⟨z, ?_, by rw [hz]; exact mul_ne_zero h2 hn⟩
  apply mul_left_cancel₀ ha
  calc
    _ = (a * z + b) * (a * z + b) - (b * b - a * c) := by ring
    _ = _ := by rw [hz, hr, sub_self, mul_zero]

/-- A single Hensel step, written as an integer divisibility. -/
theorem square_root31 {a b c : ℤ} {p : ℕ}
    (hd : a * c - b ^ 2 = 24 * (p : ℤ))
    (he : legendreSym 31 (-6 * (p : ℤ)) = 1) :
    ∃ z d : ℤ, a * z ^ 2 + 2 * b * z + c = 961 * d := by
  have hn : ((-6 * (p : ℤ) : ℤ) : ZMod 31) ≠ 0 := by
    intro hz
    have h := (legendreSym.eq_zero_iff 31 _).mpr hz
    omega
  obtain ⟨r, hr⟩ := (legendreSym.eq_one_iff 31 hn).mp he
  have hr0 : r ≠ 0 := by
    intro h
    exact hn (by simpa [h] using hr)
  have hs : 2 * r * (2 * r) = (b : ZMod 31) * b - a * c := by
    have hd' := congrArg (fun n : ℤ => (n : ZMod 31)) hd
    push_cast at hd' hr
    calc
      _ = 4 * (r * r) := by ring
      _ = -((a : ZMod 31) * c - b ^ 2) := by rw [← hr, hd']; ring
      _ = _ := by ring
  obtain ⟨u, hu, hder⟩ := simple_root31 hs (mul_ne_zero two31 hr0)
  let w : ℤ := u.val
  have hw : (31 : ℤ) ∣ a * w ^ 2 + 2 * b * w + c := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mp
    unfold w
    push_cast
    rwa [ZMod.natCast_zmod_val]
  obtain ⟨n, hn'⟩ := hw
  let v : ZMod 31 := -(n : ZMod 31) / (2 * (a * u + b))
  let j : ℤ := v.val
  have hj : (31 : ℤ) ∣ n + 2 * (a * w + b) * j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mp
    unfold j w
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    unfold v
    rw [mul_div_cancel₀ _ hder, add_neg_cancel]
  obtain ⟨m, hm⟩ := hj
  exact ⟨w + 31 * j, m + a * j ^ 2, by linarith only [hn', hm]⟩

/-- On the positive branch at 31 the old minimum can be arbitrarily
small. The threshold is the ceiling of (191 · 31²)² / 24. -/
theorem planeSupply_of_reduced31 {p : ℕ} (hs : 1403790401 ≤ p)
    (he : legendreSym 31 (-6 * (p : ℤ)) = 1)
    {t : ℤ × ℤ × ℤ} (ht : Reduced23 p t) : PlaneSupply p := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨ha, hr, hac, hd, x, y, hxy⟩ := ht
  dsimp only at ha hr hac hd hxy
  by_cases hbig : 192 ≤ a
  · exact ⟨a, b, c, hr, hac, hbig, hd, x, y, hxy⟩
  obtain ⟨z, d, hz⟩ := square_root31 hd he
  let A := 961 * a
  let r := b + a * z
  have hA : 192 ≤ A := by unfold A; omega
  have hA' : A ≤ 961 * 191 := by unfold A; omega
  have hD : A * d - r ^ 2 = 24 * (p : ℤ) := by
    unfold A r
    linarith only [hd, congrArg (fun v => a * v) hz]
  obtain ⟨k, hlo, hhi⟩ := axis_center (by omega : 0 < A) r
  let B := A * k + r
  let C := d + 2 * r * k + A * k ^ 2
  have hD' : A * C - B ^ 2 = 24 * (p : ℤ) := by
    unfold B C
    linarith only [hD]
  refine ⟨A, B, C, ?_, ?_, hA, hD', x - z * y - k * (961 * y), 961 * y, ?_⟩
  · unfold B
    rw [show 2 * |A * k + r| = |2 * (A * k + r)| by rw [abs_mul]; norm_num]
    exact abs_le.mpr ⟨hlo, hhi⟩
  · apply le_of_mul_le_mul_left _ (by omega : 0 < A)
    have ha2 := pow_le_pow_left₀ (by omega : 0 ≤ A) hA' 2
    have hp : 1403790401 ≤ (p : ℤ) := by omega
    linarith only [ha2, hp, hD', sq_nonneg B]
  · have e : binaryNorm A B C (x - z * y - k * (961 * y)) (961 * y) =
        961 * binaryNorm a b c x y := by
      unfold binaryNorm B C A r
      linarith only [congrArg (fun v => v * y ^ 2) hz]
    rw [e]
    omega

end GrossCrossings.Directional
