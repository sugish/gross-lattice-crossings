import GrossCrossings.Directional.AxisSix
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Card

/-!
# Primitive counts in the two six-axis forms

Both signs of each primitive vector are counted. We use actual integer
shells and prove their finiteness by an injective change of coordinates.
All results concern the displayed forms, with u = 1.
-/
namespace GrossCrossings.Directional

def sixPrimitive (v : ℤ × ℤ × ℤ) : Prop :=
  Nat.gcd v.1.natAbs (Nat.gcd v.2.1.natAbs v.2.2.natAbs) = 1

def sixShell (D b w c n : ℤ) : Set (ℤ × ℤ × ℤ) :=
  {v | sixPrimitive v ∧ sixNorm D b w c 1 v.1 v.2.1 v.2.2 = n}

noncomputable def sixCount (D b w c n : ℤ) : ℕ := (sixShell D b w c n).ncard

private theorem six_interval {s L : ℤ} (h : s^2 ≤ L) :
    -(L+1) ≤ s ∧ s ≤ L+1 := by
  have hn := sq_nonneg s
  constructor <;> nlinarith [sq_nonneg (s+1), sq_nonneg (s-1)]

theorem six_shell_finite {D b w c p : ℤ} (hd : 0 < D)
    (hD : D = 24*b-w^2) (hp : p = D*c-6) (hp0 : 0 < p) (n : ℤ) :
    (sixShell D b w c n).Finite := by
  let T : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ :=
    fun v => (v.1, 12*v.2.1-w*v.1, D*v.2.2+w*v.1-12*v.2.1)
  have hinj : Function.Injective T := by
    rintro ⟨x,y,z⟩ ⟨X,Y,Z⟩ he
    simp only [T, Prod.mk.injEq] at he
    obtain ⟨rfl, hy, hz⟩ := he
    have e : y = Y := by omega
    subst Y
    have e : z = Z := mul_left_cancel₀ hd.ne' (by linarith only [hz] : D*z = D*Z)
    rw [e]
  let I := Finset.Icc (-(24*D*n+1)) (24*D*n+1)
  apply Set.Finite.of_finite_image (f := T) _ hinj.injOn
  apply (I.product (I.product I)).finite_toSet.subset
  rintro _ ⟨⟨x,y,z⟩,⟨_,hv⟩,rfl⟩
  change sixNorm D b w c 1 x y z = n at hv
  have hp' : p = D*c-6*(1:ℤ)^2 := by linarith only [hp]
  have he : 24*D*n = 4*p*D*x^2 + 4*p*(12*y-w*x)^2 + 24*(D*z+w*x-12*y)^2 := by
    rw [← hv, mul_assoc 24 D, six_complete hD hp', hD]
    unfold sixForm
    ring
  have hpd : 1 ≤ 4*p*D := by nlinarith
  have hpx := mul_le_mul_of_nonneg_right hpd (sq_nonneg x)
  have hpy := mul_le_mul_of_nonneg_right (show 1 ≤ 4*p by omega) (sq_nonneg (12*y-w*x))
  change (x,12*y-w*x,D*z+w*x-12*y) ∈ I ×ˢ (I ×ˢ I)
  simp only [I, Finset.mem_product, Finset.mem_Icc]
  refine ⟨six_interval ?_, six_interval ?_, six_interval ?_⟩ <;>
    linarith only [he, hpx, hpy, sq_nonneg x, sq_nonneg (12*y-w*x), sq_nonneg (D*z+w*x-12*y)]

/-- Equality at the off-plane minimum forces exactly the signed unit lifts. -/
private theorem six_five_units {D b c p x y z : ℤ}
    (hbig : 300 < D) (hD : D = 24*b-1) (hp : p = D*c-6) (hsize : D^2 < 16*p)
    (hx : x ≠ 0) (hn : sixNorm D (b+1) 5 c 1 x y z = 4*(b+1)*c-1) :
    (x = 1 ∨ x = -1) ∧ y = 0 ∧ z = 0 := by
  have h5 : D = 24*(b+1)-5^2 := by linarith only [hD]
  have hp' : p = D*c - 6*(1:ℤ)^2 := by linarith only [hp]
  have he := six_complete h5 hp' x y z
  rw [hn, (six_unit_minimum hbig h5 (.inr rfl) hp hsize).2.1] at he
  rcases six_form_gap (y := y) hbig h5 (.inr rfl) hx with h | h
  · obtain ⟨hsgn,rfl,hf⟩ := h
    rw [hf] at he
    have ht : (D*z+5*x)^2 = 25 := by linarith only [he]
    have hb : -5 ≤ D*z+5*x ∧ D*z+5*x ≤ 5 := by
      constructor <;> nlinarith only [ht]
    refine ⟨hsgn,rfl,?_⟩
    rcases lt_trichotomy z 0 with hz | hz | hz
    · have hneg := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (show 0 ≤ D by omega)
      omega
    · exact hz
    · have hpos := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (show 0 ≤ D by omega)
      omega
  · have hp0 : 25 < 4*p := by nlinarith only [hbig, hsize]
    have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*p by omega)
    linarith only [hmul, he, hp0, sq_nonneg (D*z+5*1*x-12*1*y)]

theorem six_shell_at {D b c : ℤ} {p : ℕ} (hprime : p.Prime)
    (hbig : 300 < D) (hD : D = 24*b-1) (hp : (p : ℤ) = D*c-6)
    (hsize : D^2 < 16*(p : ℤ)) :
    sixShell D (b+1) 5 c (4*(b+1)*c-1) =
      insert (1,0,0) (insert (-1,0,0) (sixShell D b 1 c (4*(b+1)*c-1))) := by
  ext ⟨x,y,z⟩
  simp only [Set.mem_insert_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hprim, hn⟩
    by_cases hx : x = 0
    · subst x
      exact Or.inr (Or.inr ⟨hprim, (six_common_plane D b 1 (b+1) 5 c 1 y z).trans hn⟩)
    obtain ⟨hsgn,hy,hz⟩ := six_five_units (x := x) (y := y) (z := z) hbig hD hp hsize hx hn
    rcases hsgn with h | h
    · exact Or.inl ⟨h,hy,hz⟩
    · exact Or.inr (Or.inl ⟨h,hy,hz⟩)
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨hprim, hn⟩)
    · simp [sixShell, sixPrimitive, sixNorm]
    · simp [sixShell, sixPrimitive, sixNorm]
    · by_cases hx : x = 0
      · subst x
        exact ⟨hprim, (six_common_plane D (b+1) 5 b 1 c 1 y z).trans hn⟩
      exact (six_unit_missed hprime hbig hD hp hsize x y z hx hn).elim

/-- The first excess in the direction w = 5 over w = 1 occurs at the
given norm and equals two there. The earlier bound is one-sided. -/
theorem six_first_positive {D b c : ℤ} {p : ℕ} (hprime : p.Prime)
    (hbig : 300 < D) (hD : D = 24*b-1) (hp : (p : ℤ) = D*c-6)
    (hsize : D^2 < 16*(p : ℤ)) :
    IsLeast {n : ℤ | 0 < n ∧ sixCount D b 1 c n < sixCount D (b+1) 5 c n}
      (4*(b+1)*c-1) ∧
    sixCount D (b+1) 5 c (4*(b+1)*c-1) = sixCount D b 1 c (4*(b+1)*c-1) + 2 := by
  have h1 : D = 24*b - 1^2 := by linarith only [hD]
  have h5 : D = 24*(b+1)-5^2 := by linarith only [hD]
  have hp0 : 0 < (p : ℤ) := by have := sq_nonneg D; omega
  have hd : 0 < D := by omega
  have hfin := six_shell_finite hd h1 hp hp0
  let n₀ := 4*(b+1)*c-1
  have he : sixCount D (b+1) 5 c n₀ = sixCount D b 1 c n₀ + 2 := by
    have hm : (-1,0,0) ∉ sixShell D b 1 c n₀ :=
      fun h => six_unit_missed hprime hbig hD hp hsize (-1) 0 0 (by decide) h.2
    have hp' : (1,0,0) ∉ insert (-1,0,0) (sixShell D b 1 c n₀) := by
      rw [Set.mem_insert_iff]
      rintro (h | h)
      · exact (by decide : ((1,0,0) : ℤ × ℤ × ℤ) ≠ (-1,0,0)) h
      · exact six_unit_missed hprime hbig hD hp hsize 1 0 0 (by decide) h.2
    unfold sixCount
    rw [show sixShell D (b+1) 5 c n₀ = _ from six_shell_at hprime hbig hD hp hsize,
      Set.ncard_insert_of_notMem hp' ((hfin n₀).insert _),
      Set.ncard_insert_of_notMem hm (hfin n₀)]
  have hmin := six_unit_minimum hbig h5 (.inr rfl) hp hsize
  have hn : 0 < n₀ := by
    apply pos_of_mul_pos_right _ hd.le
    unfold n₀
    rw [hmin.2.1]
    have ht := mul_pos (show 0 < 4*(p : ℤ) by omega) (show 0 < b+1 by omega)
    linarith only [ht]
  have hlt' : sixCount D b 1 c n₀ < sixCount D (b+1) 5 c n₀ := by rw [he]; omega
  refine ⟨⟨⟨hn,hlt'⟩, ?_⟩, he⟩
  rintro n ⟨_,hlt⟩
  by_contra! hsmall
  apply (not_le_of_gt hlt)
  apply Set.ncard_le_ncard _ (hfin n)
  rintro ⟨x,y,z⟩ ⟨hprim,hv⟩
  by_cases hx : x = 0
  · subst x
    exact ⟨hprim, (six_common_plane D b 1 (b+1) 5 c 1 y z).trans hv⟩
  exact (hsmall.not_ge ((hmin.2.2 x y z hx).trans_eq hv)).elim

end GrossCrossings.Directional
