import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace GrossCrossings.Directional.GapPartner

variable {d e g j k : ℤ}

/-- The signed gap may vanish. No positivity or coprimality is built in. -/
def Residue (d e g j k : ℤ) : Prop := e*j-d*k ≡ g [ZMOD d*e]

theorem Residue.flip (h : Residue d e g j k) : Residue e d (-g) k j := by
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp h
  exact Int.modEq_iff_dvd.mpr ⟨-v,by linarith only [hv]⟩

theorem Residue.lift (h : Residue d e g j k) : ∃ v : ℤ, g = e*j+d*v := by
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp h
  exact ⟨e*v-k,by linarith only [hv]⟩

theorem Residue.left (h : Residue d e g j k) :
    IsCoprime g d ↔ IsCoprime e d ∧ IsCoprime j d := by
  obtain ⟨v,hv⟩ := h.lift
  constructor
  · intro hg
    have he : IsCoprime (e*j) d := by
      rw [show e*j = g+d*(-v) by linarith only [hv]]
      exact hg.add_mul_left_left _
    exact ⟨he.of_mul_left_left,he.of_mul_left_right⟩
  · rintro ⟨he,hj⟩
    rw [hv]
    exact (he.mul_left hj).add_mul_left_left _

theorem Residue.right (h : Residue d e g j k) :
    IsCoprime g e ↔ IsCoprime d e ∧ IsCoprime k e := by
  rw [← h.flip.left]
  constructor <;> rintro ⟨r,s,hs⟩ <;> exact ⟨-r,s,by linarith only [hs]⟩

/-- The signed gap is a unit at both denominators exactly when
the denominators are coprime and both numerators are units. -/
theorem Residue.units (h : Residue d e g j k) :
    IsCoprime g d ∧ IsCoprime g e ↔
    IsCoprime d e ∧ IsCoprime j d ∧ IsCoprime k e := by
  rw [h.left,h.right]
  exact ⟨fun ⟨⟨_,a⟩,b,c⟩ => ⟨b,a,c⟩,fun ⟨a,b,c⟩ => ⟨⟨a.symm,b⟩,a,c⟩⟩

theorem Residue.partner (h : Residue d e g j k) (hde : IsCoprime d e) :
    IsCoprime g d ∧ IsCoprime g e ↔ IsCoprime j d ∧ IsCoprime k e :=
  h.units.trans ⟨And.right,fun h' => ⟨hde,h'⟩⟩

theorem Residue.force (h : Residue d e g j k) (hg : IsCoprime g d) :
    IsCoprime d e := (h.left.mp hg).1.symm

/-- A common divisor of g,d is a common divisor of e,d and conversely. -/
theorem Residue.common (h : Residue d e g j k) (hj : IsCoprime j d)
    (r : ℤ) (hr : r ∣ d) : r ∣ g ↔ r ∣ e := by
  obtain ⟨v,hv⟩ := h.lift
  obtain ⟨s,t,hs⟩ := hj
  constructor
  · intro hg
    rw [show e = s*g+d*(e*t-s*v) by
      rw [hv]
      linarith only [congrArg (fun x => e*x) hs]]
    exact dvd_add (dvd_mul_of_dvd_right hg _) (dvd_mul_of_dvd_left hr _)
  · intro he
    rw [hv]
    exact dvd_add (dvd_mul_of_dvd_left he _) (dvd_mul_of_dvd_left hr _)

private theorem gcd_via_dvd {x y m : ℤ}
    (h : ∀ r : ℤ, r ∣ m → (r ∣ x ↔ r ∣ y)) : x.gcd m = y.gcd m := by
  apply Nat.dvd_antisymm
  · exact Int.dvd_gcd ((h _ (Int.gcd_dvd_right x m)).mp (Int.gcd_dvd_left x m))
      (Int.gcd_dvd_right x m)
  · exact Int.dvd_gcd ((h _ (Int.gcd_dvd_right y m)).mpr (Int.gcd_dvd_left y m))
      (Int.gcd_dvd_right y m)

/-- Arbitrary common factors, including the case g = 0. -/
theorem Residue.gcd_pair (h : Residue d e g j k) (hj : IsCoprime j d) (hk : IsCoprime k e) :
    g.gcd d = d.gcd e ∧ g.gcd e = d.gcd e := by
  refine ⟨(gcd_via_dvd (h.common hj)).trans (Int.gcd_comm e d), gcd_via_dvd ?_⟩
  intro r hr
  simpa only [dvd_neg] using h.flip.common hk r hr

end GrossCrossings.Directional.GapPartner
