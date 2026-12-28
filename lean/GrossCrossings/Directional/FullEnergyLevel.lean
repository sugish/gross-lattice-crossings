import GrossCrossings.Directional.FullEnergyFrame
import GrossCrossings.Directional.FullEnergyDyadic

/-!
# Counting a fixed nonzero Gram-difference level

Split h = |det A| as g*n, where g is the gcd of h and the two
coordinates of the prescribed lattice vector. The loss g from counting
lattices is removed by the congruence on the skew variable.
-/

namespace GrossCrossings.Directional.FullEnergy
open Finset EnergySelect

def common (v : ℤ → Pt) (q : Quad) :=
  (order q).gcd (Int.gcd (v (skewOf q)).1 (v (skewOf q)).2)

def quotient (v : ℤ → Pt) (q : Quad) := order q / common v q

theorem decomposition (v : ℤ → Pt) (q : Quad) :
    common v q * quotient v q = order q :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem order_positive {q : Quad} (hq : selected q) : 0 < order q :=
  Int.natAbs_pos.mpr (abs_pos.mp hq.1)

theorem fixed_parameters {V N d m : ℕ} {t : ℤ} {s : Sym} {v : ℤ → Pt}
    (hN : 8*V^2 ≤ N) (hv : (v t).1 ≠ 0 ∨ (v t).2 ≠ 0)
    (hm : ∀ q, gram q = s → v (skewOf q) ∈ columnLattice (plus q).1 (plus q).2)
    (L : Finset Quad) (hL : ∀ q ∈ L, q ∈ quads V ∧ gram q = s ∧ selected q ∧
      common v q = d ∧ skewOf q = t ∧ quotient v q = m) :
    L.card*m ≤ peak N * (216*(2*V)^2) := by
  by_cases hn : L.Nonempty
  · have ho (q : Quad) (hq : q ∈ L) : order q = d*m := by
      obtain ⟨_,_,_,hd,_,hm'⟩ := hL _ hq
      rw [← hd,← hm',decomposition]
    obtain ⟨a,ha⟩ := hn
    obtain ⟨ha',_,hsel,hd,ht,_⟩ := hL a ha
    have hp : 0 < d*m := by rw [← ho _ ha]; exact order_positive hsel
    have hd' : 0 < d := Nat.pos_of_mul_pos_right hp
    have hb := peak_bound hp ((ho _ ha).symm.le.trans ((det_bounds ha').1.trans hN))
    unfold common at hd
    rw [ht,ho _ ha] at hd
    have hplus : Set.InjOn plus (L : Set Quad) := by
      intro x hx y hy h
      obtain ⟨_,gx,sx,_,tx,_⟩ := hL x hx
      obtain ⟨_,gy,_,_,ty,_⟩ := hL y hy
      exact plus_injective (order_positive sx) (gx.trans gy.symm) (tx.trans ty.symm) h
    have hk := short_lattices (V := 2*V) hp (v t) hv (L.image plus) (by
      intro p hp'
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp'
      obtain ⟨hq',hg,_,_,ht',_⟩ := hL q hq
      obtain ⟨h₁,h₂⟩ := plus_height hq'
      exact ⟨h₁,h₂,ho q hq,ht' ▸ hm _ hg⟩)
    rw [card_image_of_injOn hplus,hd] at hk
    apply le_of_mul_le_mul_left _ hd'
    calc
      d*(L.card*m) = L.card*(d*m) := by ring
      _ ≤ d*(d*m).divisors.card * (216*(2*V)^2) := hk
      _ ≤ d*(peak N * (216*(2*V)^2)) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
  · simp [not_nonempty_iff_eq_empty.mp hn]

def perLevel (V N l : ℕ) :=
  peak N * (l*((4+17*peak N)*(peak N * (216*(2*V)^2))))

/-- Fixed nonzero Gram difference after frame selection. -/
theorem level {V N l : ℕ} {s : Sym} (hN : 8*V^2 ≤ N) (hN' : 64*V^4 ≤ N)
    (hl : 8*V^2 < 2^l) (hne : s ≠ 0)
    (hs : |s.1| ≤ 4*(V:ℤ)^2 ∧ |s.2.1| ≤ 4*(V:ℤ)^2 ∧ |s.2.2| ≤ 4*(V:ℤ)^2)
    (S : Finset Quad) (hS : ∀ q ∈ S, q ∈ quads V ∧ gram q = s ∧ selected q) :
    S.card ≤ perLevel V N l := by
  obtain ⟨c,w,v,hc,hw,hv,hm,hg⟩ := choose_vector hne hs
  have hb : c.natAbs ≤ N := by
    refine le_trans ?_ hN
    zify
    linarith only [hw]
  apply dyadic (s := s) (w := w) (Int.natAbs_pos.mpr hc) hb (common v)
    (quotient v) skewOf l S
  · intro q hq
    obtain ⟨hq,he,hsel⟩ := hS _ hq
    obtain ⟨h₁,h₂⟩ := det_bounds hq
    have hp := order_positive hsel
    have hf := decomposition v q
    have hp' : 0 < common v q * quotient v q := by rw [hf]; exact hp
    have hq' : 0 < quotient v q := Nat.pos_of_mul_pos_left hp'
    have hd : quotient v q ∣ order q := ⟨common v q,by rw [mul_comm,hf]⟩
    have hd' : (common v q:ℤ) ∣ ↑(Int.gcd (v (skewOf q)).1 (v (skewOf q)).2) :=
      Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
    obtain ⟨hc',hz⟩ := hg (skewOf q) (common v q)
      (hd'.trans (Int.gcd_dvd_left _ _)) (hd'.trans (Int.gcd_dvd_right _ _))
    refine ⟨by simpa using Int.natAbs_dvd_natAbs.mpr hc',hq',
      (Nat.le_of_dvd hp hd).trans_lt (h₁.trans_lt hl),hz,?_,?_,?_⟩
    · rw [← Nat.cast_mul,hf,order,Int.natCast_natAbs]
      exact hsel.2
    · rw [← he,← factors,Int.natAbs_mul]
      exact hd.trans (dvd_mul_right _ _)
    · rw [← he]
      exact h₂.trans hN'
  · intro d t m L hL
    refine fixed_parameters (d := d) hN (hv t) hm L ?_
    intro q hq
    obtain ⟨h,ht⟩ := hL _ hq
    obtain ⟨h₁,h₂,h₃⟩ := hS q h
    exact ⟨h₁,h₂,h₃,ht⟩

end GrossCrossings.Directional.FullEnergy
