import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.PNat.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.RingTheory.Ideal.Operations

/-!
# Positive content and primitive integer columns

The sign stays on the primitive vector. All nonzero columns, including
opposite signs, occur exactly once. The extended nonnegative sum needs
no summability hypothesis.
-/

namespace GrossCrossings.Directional.HaarPrimitive

open scoped ENNReal

variable {n : ℕ}

def content (v : Fin n → ℤ) : ℕ := Finset.univ.gcd (fun i => (v i).natAbs)

def Primitive (v : Fin n → ℤ) : Prop := content v = 1

theorem content_zero (v : Fin n → ℤ) : content v = 0 ↔ v = 0 := by
  simp [content, Finset.gcd_eq_zero_iff, funext_iff]

theorem content_pos {v : Fin n → ℤ} (hv : v ≠ 0) : 0 < content v :=
  Nat.pos_of_ne_zero ((content_zero v).not.mpr hv)

theorem content_dvd (v : Fin n → ℤ) (i : Fin n) : (content v : ℤ) ∣ v i :=
  Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))

theorem content_smul (k : ℕ) (v : Fin n → ℤ) : content (k • v) = k * content v := by
  simp [content, Pi.smul_apply, Int.natAbs_mul, Finset.gcd_mul_left]

theorem Primitive.ne_zero {v : Fin n → ℤ} (hv : Primitive v) : v ≠ 0 :=
  (content_zero v).not.mp (by rw [show content v = 1 from hv]; decide)

/-- A primitive vector is precisely one admitting an integral dual row. -/
theorem primitive_iff (v : Fin n → ℤ) :
    Primitive v ↔ ∃ w : Fin n → ℤ, ∑ i, w i * v i = 1 := by
  constructor
  · intro hv
    rw [← Ideal.mem_span_range_iff_exists_fun]
    let I := Ideal.span (Set.range v)
    have hm (s : Finset (Fin n)) : (↑(s.gcd (fun i => (v i).natAbs)) : ℤ) ∈ I := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        let g := s.gcd (fun j => (v j).natAbs)
        have h : v i ∈ I := Ideal.subset_span (Set.mem_range_self i)
        rw [Finset.gcd_insert]
        change (↑(Nat.gcd (v i).natAbs g) : ℤ) ∈ I
        have hbez := Int.gcd_eq_gcd_ab (v i) (g : ℤ)
        rw [show Int.gcd (v i) (g : ℤ) = Nat.gcd (v i).natAbs g by
          simp [Int.gcd]] at hbez
        rw [hbez]
        exact I.add_mem (I.mul_mem_right _ h) (I.mul_mem_right _ ih)
    have hc : (content v : ℤ) ∈ I := hm Finset.univ
    rw [show content v = 1 from hv, Nat.cast_one] at hc
    exact hc
  · rintro ⟨w, hw⟩
    have h : (content v : ℤ) ∣ 1 := by
      rw [← hw]
      exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (content_dvd v i) _
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd.mp h)

def part (v : Fin n → ℤ) : Fin n → ℤ := fun i => v i / content v

theorem recover (v : Fin n → ℤ) : content v • part v = v := by
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul]
  exact Int.mul_ediv_cancel' (content_dvd v i)

theorem primitive_part {v : Fin n → ℤ} (hv : v ≠ 0) : Primitive (part v) := by
  apply Nat.eq_of_mul_eq_mul_left (content_pos hv)
  rw [← content_smul, recover, mul_one]

theorem part_smul (k : ℕ+) {v : Fin n → ℤ} (hv : Primitive v) :
    part ((k : ℕ) • v) = v := by
  have h := recover ((k : ℕ) • v)
  rw [content_smul, show content v = 1 from hv, mul_one] at h
  funext i
  have hi := congrFun h i
  simp only [Pi.smul_apply, nsmul_eq_mul] at hi
  exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr k.ne_zero) hi

def decompose (n : ℕ) : {v : Fin n → ℤ // v ≠ 0} ≃ ℕ+ × {w : Fin n → ℤ // Primitive w} where
  toFun v := (⟨content v.1, content_pos v.2⟩, ⟨part v.1, primitive_part v.2⟩)
  invFun p := ⟨(p.1 : ℕ) • p.2.1, by
    apply (content_zero _).not.mp
    rw [content_smul, show content p.2.1 = 1 from p.2.2, mul_one]
    exact p.1.ne_zero⟩
  left_inv v := Subtype.ext (recover v.1)
  right_inv p := by
    apply Prod.ext
    · apply PNat.eq
      change content ((p.1 : ℕ) • p.2.1) = (p.1 : ℕ)
      rw [content_smul, show content p.2.1 = 1 from p.2.2, mul_one]
    · exact Subtype.ext (part_smul p.1 p.2.2)

theorem tsum (f : (Fin n → ℤ) → ℝ≥0∞) :
    (∑' v : {v : Fin n → ℤ // v ≠ 0}, f v.1) =
      ∑' k : ℕ+, ∑' w : {w : Fin n → ℤ // Primitive w}, f ((k : ℕ) • w.1) := by
  rw [← (decompose n).symm.tsum_eq (fun v => f v.1), ENNReal.tsum_prod']
  rfl

end GrossCrossings.Directional.HaarPrimitive
