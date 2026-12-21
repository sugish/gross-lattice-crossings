import Mathlib

/-!
# Realizing the three optimal long-axis congruences

For D in a residue class 13, 17, or 23 modulo 24 one has D² = 1+24t.
If y² + 6p vanishes modulo D, choose u = −4ty and v = D. Then
6u ≡ y (mod D), whereas the choices of b and w handle the part of
the discriminant supported at 2 and 3. This works for composite D.
-/

namespace LowerLaw

private theorem combine {c D n : ℤ} (ht : c ∣ D^2-1)
    (hn : c ∣ n) (hd : D ∣ n) : c*D ∣ n := by
  obtain ⟨s, hs⟩ := ht
  obtain ⟨a, ha⟩ := hn
  obtain ⟨r, hr⟩ := hd
  refine ⟨D*a - s*r, ?_⟩
  linear_combination D^2 * ha - (D^2-1) * hr - D*r * hs

private theorem build {p D c b w : ℤ} (h24 : c ∣ 24)
    (hw : c ∣ 4*w) (hp : c ∣ p+b)
    (ht : 24 ∣ D^2-1) (hy : ∃ y : ℤ, D ∣ y^2+6*p) :
    ∃ u v : ℤ, c*D ∣ p + 6*u^2 - w*u*v + b*v^2 := by
  obtain ⟨y, r, hr⟩ := hy
  obtain ⟨t, h⟩ := ht
  have hs : c ∣ D^2-1 := h24.trans ⟨t, h⟩
  refine ⟨-4*t*y, D, combine hs ?_ ?_⟩
  · have he : p + 6*(-4*t*y)^2 - w*(-4*t*y)*D + b*D^2 =
        (p+b) + 24*(4*t^2*y^2) + 4*w*(t*y*D) + b*(D^2-1) := by ring
    rw [he]
    exact dvd_add (dvd_add (dvd_add hp (dvd_mul_of_dvd_left h24 _))
      (dvd_mul_of_dvd_left hw _)) (dvd_mul_of_dvd_right hs _)
  · refine ⟨p*(2*D - D^3) + 96*t^2*r + 4*w*t*y + b*D, ?_⟩
    linear_combination 96*t^2 * hr + p*(D^2-1+24*t) * h

private theorem sq24 {D r : ℕ} (hr : D % 24 = r)
    (hs : 24 ∣ (r : ℤ)^2-1) : 24 ∣ (D : ℤ)^2-1 := by
  have hm : (24 : ℤ) ∣ (D : ℤ) - r := by omega
  rw [show (D : ℤ)^2-1 = ((D : ℤ) - r)*((D : ℤ) + r) + ((r : ℤ)^2-1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hm _) hs

theorem build13 {p : ℤ} {D : ℕ} (hp : p % 24 = 1) (hr : D % 24 = 13)
    (hy : ∃ y : ℤ, (D : ℤ) ∣ y^2+6*p) (hs : 300 ≤ 3*D) :
    ∃ b u v : ℤ, 3*(D : ℤ) = 24*b - 3^2 ∧ 6 ≤ b ∧
      3*(D : ℤ) ∣ p + 6*u^2 - 3*u*v + b*v^2 := by
  let b : ℤ := (3*(D : ℤ)+9)/24
  have hb : 3 ∣ p+b := by dsimp [b]; omega
  obtain ⟨u,v,h⟩ := build (w := 3) (by decide) (by decide) hb
    (sq24 hr (by norm_num)) hy
  exact ⟨b,u,v,by dsimp [b]; omega, by dsimp [b]; omega, h⟩

theorem build17 {p : ℤ} {D : ℕ} (hp : p % 24 = 1) (hr : D % 24 = 17)
    (hy : ∃ y : ℤ, (D : ℤ) ∣ y^2+6*p) (hs : 300 ≤ 4*D) :
    ∃ b u v : ℤ, 4*(D : ℤ) = 24*b - 2^2 ∧ 6 ≤ b ∧
      4*(D : ℤ) ∣ p + 6*u^2 - 2*u*v + b*v^2 := by
  let b : ℤ := (4*(D : ℤ)+4)/24
  have hb : 4 ∣ p+b := by dsimp [b]; omega
  obtain ⟨u,v,h⟩ := build (w := 2) (by decide) (by decide) hb
    (sq24 hr (by norm_num)) hy
  exact ⟨b,u,v,by dsimp [b]; omega, by dsimp [b]; omega, h⟩

theorem build23 {p : ℤ} {D : ℕ} (_hp : p % 24 = 1) (hr : D % 24 = 23)
    (hy : ∃ y : ℤ, (D : ℤ) ∣ y^2+6*p) (hs : 300 ≤ D) :
    ∃ b u v : ℤ, (D : ℤ) = 24*b - 5^2 ∧ 6 ≤ b ∧
      (D : ℤ) ∣ p + 6*u^2 - 5*u*v + b*v^2 := by
  let b : ℤ := ((D : ℤ)+25)/24
  obtain ⟨u,v,h⟩ := build (w := 5) (b := b) (c := 1) (p := p) (by decide)
    (by decide) (one_dvd _) (sq24 hr (by norm_num)) hy
  rw [one_mul] at h
  exact ⟨b,u,v,by dsimp [b]; omega, by dsimp [b]; omega, h⟩

private theorem transport {c p y u : ℤ} (hy : c ∣ y-u) (hu : c ∣ u^2+6*p) :
    c ∣ y^2+6*p := by
  rw [show y^2+6*p = (y-u)*(y+u)+(u^2+6*p) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hy _) hu

theorem build_mul {p : ℤ} {c q : ℕ} (h : Nat.Coprime c q)
    (hc : ∃ y : ℤ, (c : ℤ) ∣ y^2+6*p) (hq : ∃ y : ℤ, (q : ℤ) ∣ y^2+6*p) :
    ∃ y : ℤ, ((c*q : ℕ) : ℤ) ∣ y^2+6*p := by
  obtain ⟨m,n,hBez⟩ : ∃ m n : ℤ, (c : ℤ)*m + (q : ℤ)*n = 1 := by
    refine ⟨Nat.gcdA c q, Nat.gcdB c q, ?_⟩
    simpa only [h.gcd_eq_one, Nat.cast_one] using (Nat.gcd_eq_gcd_ab c q).symm
  obtain ⟨u, hu⟩ := hc
  obtain ⟨v, hv⟩ := hq
  let y := (q : ℤ)*n*u + (c : ℤ)*m*v
  have hyc : (c : ℤ) ∣ y-u := by
    refine ⟨m*(v-u), ?_⟩
    dsimp [y]
    linear_combination u * hBez
  have hyq : (q : ℤ) ∣ y-v := by
    refine ⟨n*(u-v), ?_⟩
    dsimp [y]
    linear_combination v * hBez
  obtain ⟨r, hr⟩ := transport hyc hu
  obtain ⟨s, hs⟩ := transport hyq hv
  refine ⟨y, m*s + n*r, ?_⟩
  rw [Nat.cast_mul]
  linear_combination (q : ℤ)*n * hr + (c : ℤ)*m * hs - (y^2+6*p) * hBez

end LowerLaw

#print axioms LowerLaw.build13
#print axioms LowerLaw.build17
#print axioms LowerLaw.build23

#print axioms LowerLaw.build_mul
