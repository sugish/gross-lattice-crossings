import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Folding a signed gap, including common factors

For odd d,e and nonzero signed g, inverse representatives are encoded
by 4*j*b - d*p = 1. The unimodular matrix with rows (4*j,p), (d,b)
takes (z,4*g) to (4*j',e) for an exact gap lift. In particular no
division by d modulo e or e modulo d occurs.
-/

namespace GrossCrossings.Directional.FoldLift

variable {d e g j k b p z : ℤ}

/-- Unit numerator pairs, before choosing canonical representatives. -/
def Gap (d e g j k : ℤ) : Prop :=
  IsCoprime j d ∧ IsCoprime k e ∧ e*j - d*k ≡ g [ZMOD d*e]

/-- The three arithmetic conditions on z in (G1). -/
def Fold (d e g z : ℤ) : Prop :=
  IsCoprime z (4*|g|) ∧ e ≡ d*z [ZMOD 4*|g|] ∧
    IsCoprime ((e - d*z)/(4*g)) d

/-- Graph of the correspondence, using an integral inverse witness. -/
def Link (d e g j z : ℤ) : Prop :=
  ∃ b p : ℤ, e = d*z + 4*g*b ∧ 4*j*b - d*p = 1

private theorem coprime_linear {x y a b c k u v : ℤ}
    (h : IsCoprime x y) (hx : x = a*u + b*v) (hy : y = c*u + k*v) :
    IsCoprime u v := by
  obtain ⟨r,s,h⟩ := h
  refine ⟨r*a+s*c, r*b+s*k, ?_⟩
  rw [hx,hy] at h
  exact (show (r*a+s*c)*u + (r*b+s*k)*v = r*(a*u+b*v) + s*(c*u+k*v) by ring).trans h

private theorem coprime_move {x y d : ℤ}
    (h : IsCoprime x d) (he : x ≡ y [ZMOD d]) : IsCoprime y d := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp he
  rw [show y = x+d*k by linarith only [hk]]
  exact h.add_mul_left_left k

private theorem scale_abs (g : ℤ) : 4*|g| = |4*g| := by
  rcases le_total 0 g with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (show 0 ≤ 4*g by linarith only [h])]
  · rw [abs_of_nonpos h, abs_of_nonpos (show 4*g ≤ 0 by linarith only [h])]
    ring

private theorem cp_abs (z g : ℤ) : IsCoprime z (4*|g|) ↔ IsCoprime z (4*g) := by
  rw [scale_abs]
  rcases le_total 0 (4*g) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    constructor <;> rintro ⟨r,s,hs⟩ <;> exact ⟨r,-s,by linarith only [hs]⟩

private theorem cp_four {x : ℤ} (hx : Odd x) : IsCoprime 4 x := by
  obtain ⟨u,hu⟩ := hx
  refine ⟨u^2, 1-2*u, ?_⟩
  rw [hu]
  ring

private theorem invert_four (hd : Odd d) (hj : IsCoprime j d) :
    ∃ b p : ℤ, 4*j*b-d*p=1 := by
  obtain ⟨b,p,h⟩ := (cp_four hd).mul_left hj
  exact ⟨b,-p,by linarith only [h]⟩

private theorem link_fold (hg : g ≠ 0) (hc : IsCoprime z (4*g))
    (h : Link d e g j z) : Fold d e g z := by
  obtain ⟨b,p,he,hb⟩ := h
  have hg4 : 4*g ≠ 0 := mul_ne_zero (by decide) hg
  have hsub : e-d*z = 4*g*b := by linarith only [he]
  refine ⟨(cp_abs z g).mpr hc, ?_, ?_⟩
  · rw [scale_abs, Int.modEq_abs]
    exact (Int.modEq_iff_dvd.mpr (show (4*g) ∣ e-d*z from ⟨b,hsub⟩)).symm
  · rw [Int.ediv_eq_of_eq_mul_right hg4 hsub]
    exact ⟨4*j,-p,by linarith only [hb]⟩

/-- Every unit pair satisfying the gap has a folded label. -/
theorem forward (hd : Odd d) (he : Odd e) (hg : g ≠ 0) (h : Gap d e g j k) :
    ∃ z, Fold d e g z ∧ Link d e g j z := by
  obtain ⟨hj,hk,hgap⟩ := h
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp hgap
  let k' := k + e*(-v)
  have heq : g = e*j - d*k' := by
    dsimp only [k']
    linarith only [hv]
  obtain ⟨b,p,hb⟩ := invert_four hd hj
  let z := 4*k'*b - e*p
  have hz : e = d*z + 4*g*b := by
    dsimp only [z]
    rw [heq]
    linarith only [congrArg (fun x => e*x) hb]
  have hk' : 4*k' = (4*j)*z + p*(4*g) := by
    dsimp only [z]
    rw [heq]
    linarith only [congrArg (fun x => (4*k')*x) hb]
  have hc : IsCoprime z (4*g) :=
    coprime_linear ((cp_four he).mul_left (hk.add_mul_left_left (-v))) hk'
      (show e = d*z + b*(4*g) by linarith only [hz])
  have hl : Link d e g j z := ⟨b,p,hz,hb⟩
  exact ⟨z, link_fold hg hc hl, hl⟩

/-- Each folded unit gives an exact gap lift, without adjusting
the two inverses to be coprime to the product of the moduli. -/
theorem backward (hd : Odd d) (h : Fold d e g z) :
    ∃ j k, Gap d e g j k ∧ Link d e g j z ∧ e*j - d*k = g := by
  obtain ⟨hz,hcon,hb⟩ := h
  let b := (e-d*z)/(4*g)
  rw [scale_abs, Int.modEq_abs] at hcon
  have hb' : e = d*z + 4*g*b := by
    have he := Int.ediv_mul_cancel (Int.modEq_iff_dvd.mp hcon.symm)
    dsimp only [b]
    linarith only [he]
  obtain ⟨j,p,hj⟩ := invert_four hd hb
  have hu : 4*j*b-d*p=1 := by
    change 4*b*j-d*p=1 at hj
    linarith only [hj]
  let k := j*z + g*p
  have heq : e*j-d*k=g := by
    dsimp only [k]
    rw [hb']
    linarith only [congrArg (fun x => g*x) hu]
  have hz' : z = b*(4*k) + (-p)*e := by
    dsimp only [k]
    rw [hb']
    linarith only [congrArg (fun x => z*x) hu]
  have hc : IsCoprime (4*k) e :=
    coprime_linear ((cp_abs z g).mp hz) hz'
      (show 4*g = (-d)*(4*k)+(4*j)*e by linarith only [heq])
  have hk : IsCoprime k e := hc.of_mul_left_right
  refine ⟨j,k,⟨?_,hk,?_⟩,⟨b,p,hb',hu⟩,heq⟩
  · exact ⟨4*b,-p,by linarith only [hu]⟩
  · rw [heq]

private theorem reduced (a m : ℤ) : a ≡ a % m [ZMOD m] :=
  (Int.emod_emod a m).symm

private theorem normalized_eq {x y m : ℤ} (hx : x%m = x) (hy : y%m = y)
    (h : x ≡ y [ZMOD m]) : x = y :=
  hx.symm.trans ((show x%m = y%m from h).trans hy)

/-- Changing the representative of a unit numerator changes only
the Bézout witness, even if the moduli are not coprime. -/
theorem Link.move_j {j' : ℤ} (h : Link d e g j z) (hj : j ≡ j' [ZMOD d]) :
    Link d e g j' z := by
  obtain ⟨b,p,he,hb⟩ := h
  obtain ⟨r,hr⟩ := Int.modEq_iff_dvd.mp hj
  refine ⟨b,p+4*r*b,he,?_⟩
  rw [show j' = j+d*r by linarith only [hr]]
  linarith only [hb]

theorem Link.move_z {z' : ℤ} (h : Link d e g j z) (hz : z ≡ z' [ZMOD 4*g]) :
    Link d e g j z' := by
  obtain ⟨b,p,he,hb⟩ := h
  obtain ⟨r,hr⟩ := Int.modEq_iff_dvd.mp hz
  refine ⟨b-d*r,p-4*j*r,?_,?_⟩
  · rw [show z' = z+4*g*r by linarith only [hr]]
    linarith only [he]
  · linarith only [hb]

theorem Gap.move {j' k' : ℤ} (h : Gap d e g j k)
    (hj : j ≡ j' [ZMOD d]) (hk : k ≡ k' [ZMOD e]) :
    Gap d e g j' k' := by
  refine ⟨coprime_move h.1 hj, coprime_move h.2.1 hk, ?_⟩
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp hj
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp hk
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp h.2.2
  rw [Int.modEq_iff_dvd]
  refine ⟨w-u+v,?_⟩
  rw [show j' = j+d*u by linarith only [hu], show k' = k+e*v by linarith only [hv]]
  linarith only [hw]

/-- The folded label is unique modulo the signed gap scale. -/
theorem Link.unique_z {z' : ℤ} (h : Link d e g j z)
    (h' : Link d e g j z') (hd : d ≠ 0) : z ≡ z' [ZMOD 4*|g|] := by
  obtain ⟨b,p,he,hb⟩ := h
  obtain ⟨b',p',he',hb'⟩ := h'
  have hc : IsCoprime d (4*j) := ⟨-p,b,by linarith only [hb]⟩
  have hbdiv : d ∣ b'-b :=
    hc.dvd_of_dvd_mul_left ⟨p'-p,by linarith only [hb,hb']⟩
  obtain ⟨r,hr⟩ := hbdiv
  rw [scale_abs,Int.modEq_abs,Int.modEq_iff_dvd]
  refine ⟨-r,mul_left_cancel₀ hd ?_⟩
  linarith only [he,he',congrArg (fun x => 4*g*x) hr]

theorem Link.unique_j {j' : ℤ} (h : Link d e g j z)
    (h' : Link d e g j' z) (hg : g ≠ 0) : j ≡ j' [ZMOD d] := by
  obtain ⟨b,p,he,hb⟩ := h
  obtain ⟨b',p',he',hb'⟩ := h'
  have hbb : b = b' := by
    apply mul_left_cancel₀ (show 4*g ≠ 0 from mul_ne_zero (by decide) hg)
    linarith only [he,he']
  subst b'
  have hc : IsCoprime d (4*b) := ⟨-p,j,by linarith only [hb]⟩
  exact Int.modEq_iff_dvd.mpr (hc.dvd_of_dvd_mul_left ⟨p'-p,by linarith only [hb,hb']⟩)

theorem Gap.unique_k {k' : ℤ} (h : Gap d e g j k)
    (h' : Gap d e g j k') (hd : d ≠ 0) : k ≡ k' [ZMOD e] := by
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp h.2.2
  obtain ⟨v',hv'⟩ := Int.modEq_iff_dvd.mp h'.2.2
  rw [Int.modEq_iff_dvd]
  refine ⟨v'-v,mul_left_cancel₀ hd ?_⟩
  linarith only [hv,hv']

/-- Unit pairs modulo d and e, with one canonical representative per class. -/
abbrev GapClasses (d e g : ℤ) :=
  {x : ℤ × ℤ // Gap d e g x.1 x.2 ∧ x.1%d = x.1 ∧ x.2%e = x.2}

/-- Unit labels modulo 4|g|, with one canonical representative per class. -/
abbrev FoldClasses (d e g : ℤ) :=
  {z : ℤ // Fold d e g z ∧ z%(4*|g|) = z}

private theorem odd_ne_zero {x : ℤ} (h : Odd x) : x ≠ 0 := by
  obtain ⟨u,hu⟩ := h
  omega

private theorem gap_ext (hd : d ≠ 0) {x x' : GapClasses d e g}
    (h : x.val.1 = x'.val.1) : x = x' := by
  have hx := x.property.1
  rw [h] at hx
  exact Subtype.ext (Prod.ext h (normalized_eq x.property.2.2 x'.property.2.2
    (hx.unique_k x'.property.1 hd)))

/-- (G1) as a bijection of residue classes, retaining the graph
of the inverse witness. There is no restriction on gcd(d,e). -/
theorem fold_equiv (hd : Odd d) (he : Odd e) (hg : g ≠ 0) :
    ∃ f : GapClasses d e g ≃ FoldClasses d e g,
      ∀ x, Link d e g x.val.1 (f x).val := by
  have hd0 := odd_ne_zero hd
  have h₁ : ∀ x : GapClasses d e g, ∃ y : FoldClasses d e g,
      Link d e g x.val.1 y.val := by
    intro x
    obtain ⟨z,hz,hl⟩ := forward hd he hg x.property.1
    have hm : z ≡ z%(4*|g|) [ZMOD 4*g] := by
      rw [← Int.modEq_abs, ← scale_abs]
      exact reduced _ _
    have hl' := hl.move_z hm
    have hc := coprime_move ((cp_abs z g).mp hz.1) hm
    exact ⟨⟨_, link_fold hg hc hl', Int.emod_emod z _⟩, hl'⟩
  let f (x : GapClasses d e g) := Classical.choose (h₁ x)
  have hf : ∀ x, Link d e g x.val.1 (f x).val :=
    fun x => Classical.choose_spec (h₁ x)
  have hinj : Function.Injective f := by
    intro x x' h
    have hr := hf x
    rw [h] at hr
    exact gap_ext hd0 (normalized_eq x.property.2.1 x'.property.2.1
      (hr.unique_j (hf x') hg))
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨j,k,hjk,hl,_⟩ := backward hd y.property.1
    let x : GapClasses d e g := ⟨(j%d,k%e),hjk.move (reduced j d) (reduced k e),
      Int.emod_emod j d, Int.emod_emod k e⟩
    exact ⟨x, Subtype.ext (normalized_eq (f x).property.2 y.property.2
      ((hf x).unique_z (hl.move_j (reduced j d)) hd0))⟩
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩, hf⟩

/-- Either numerator can be placed first by reversing the signed gap. -/
theorem Gap.swap (h : Gap d e g j k) : Gap e d (-g) k j := by
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp h.2.2
  refine ⟨h.2.1,h.1,?_⟩
  rw [Int.modEq_iff_dvd]
  exact ⟨-v, by linarith only [hv]⟩

/-- Any inverse representative recovers the label by exact integer
division, independently of the lift. Apply this also to the swapped gap. -/
theorem Link.recover (h : Link d e g j z) (hd : d ≠ 0)
    (inv : 4*j*b ≡ 1 [ZMOD d]) :
    d ∣ e-4*g*b ∧ z ≡ (e-4*g*b)/d [ZMOD 4*|g|] := by
  obtain ⟨a,p,he,ha⟩ := h
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp inv
  have hc : IsCoprime d (4*j) := ⟨-p,a,by linarith only [ha]⟩
  have hbdiv : d ∣ a-b :=
    hc.dvd_of_dvd_mul_left ⟨p+t,by linarith only [ha,ht]⟩
  obtain ⟨r,hr⟩ := hbdiv
  have hdiv : e-4*g*b = d*(z+4*g*r) := by
    linarith only [he,congrArg (fun x => 4*g*x) hr]
  refine ⟨⟨_,hdiv⟩,?_⟩
  rw [Int.ediv_eq_of_eq_mul_right hd hdiv,scale_abs,Int.modEq_abs,Int.modEq_iff_dvd]
  exact ⟨r, by ring⟩

/-- The two labels for the reversed gaps are mutual inverses. The
cancellation below takes place in ℤ, never modulo the opposite denominator. -/
theorem Link.inverse {z' : ℤ} (hl : Link d e g j z)
    (hl' : Link e d (-g) k z') (h : Gap d e g j k)
    (hd : d ≠ 0) (he : e ≠ 0) : z*z' ≡ 1 [ZMOD 4*|g|] := by
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp h.2.2
  let k' := k-e*v
  have hk : k ≡ k' [ZMOD e] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-v, by dsimp only [k']; ring⟩
  have hgap : g = e*j-d*k' := by
    dsimp only [k']
    linarith only [hv]
  obtain ⟨b,p,hez,hb⟩ := hl
  obtain ⟨c,s,hdz,hc⟩ := hl'.move_j hk
  have hz : z = 4*k'*b-e*p := by
    apply mul_left_cancel₀ hd
    linarith only [hez,congrArg (fun x => e*x) hb,congrArg (fun x => 4*b*x) hgap]
  have hzcb : z*c-b = e*(b*s-p*c) := by
    rw [hz]
    linarith only [congrArg (fun x => b*x) hc]
  rw [scale_abs,Int.modEq_abs,Int.modEq_iff_dvd]
  refine ⟨p*c-b*s,mul_left_cancel₀ he ?_⟩
  linarith only [hez,congrArg (fun x => z*x) hdz,congrArg (fun x => 4*g*x) hzcb]

end GrossCrossings.Directional.FoldLift
