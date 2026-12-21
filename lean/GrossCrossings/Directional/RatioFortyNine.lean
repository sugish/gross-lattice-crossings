import GrossCrossings.Directional.RatioExcess
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# An infinite family with ratio 49 on axis 96

At p = 41 mod 48, choose two completions of the block (4,7,4).
Up to (p+49)/6 the only primitive representations come from the signed
axis pair or the signed second basis vector. The two off-axis lifts have
shifts 4 and -28, giving excesses above p/6 in the ratio 1 to 49.
-/

namespace GrossCrossings.Directional.RatioFortyNine

open WitnessBridge RatioExcess

def F (v u : ℤ) := 7*v^2-4*u*v+4*u^2

def matrix (p : ℕ) (v u : ℤ) : Mat :=
  polar (((p:ℤ)+F v u)/96) 4 4 7 v u

def left (p : ℕ) : Mat :=
  if (p:ℤ) % 96 = 41 then matrix p 3 1 else matrix p 1 0

def right (p : ℕ) : Mat :=
  if (p:ℤ) % 96 = 41 then matrix p (-1) 3 else matrix p (-3) 2

def low (p : ℕ) := ((p:ℤ)+1)/6
def high (p : ℕ) := ((p:ℤ)+49)/6

variable {p : ℕ} {M N : Mat} {v u m h k : ℤ}

private structure Model (p : ℕ) (M : Mat) (h : ℤ) : Prop where
  adm : Admissible p M
  expand : ∃ a t : ℤ, -28 ≤ t ∧ t ≤ 28 ∧ 96*h = 16*(p:ℤ)+t^2 ∧
    ∀ x y z, 96 * norm M (x,y,z) =
      4*(p:ℤ)*(6*x^2+(2*y-x)^2)+(96*z+a*x+t*y)^2

private theorem model (hc : 96 ∣ (p:ℤ)+F v u) (hl : -28 ≤ 4*v-8*u)
    (hr : 4*v-8*u ≤ 28) (he : 96*h = 16*(p:ℤ)+(4*v-8*u)^2) :
    Model p (matrix p v u) h := by
  let c := ((p:ℤ)+F v u)/96
  have hd : 96*c = (p:ℤ)+4*u^2-4*u*v+7*v^2 := by
    rw [show 96*c = (p:ℤ)+F v u from Int.mul_ediv_cancel' hc,F]
    ring
  constructor
  · refine ⟨?_,⟨c,4,4,7,v,u,rfl⟩,Or.inl ⟨by change (0:ℤ)<8; decide,?_⟩⟩
    · change (polar c 4 4 7 v u).det = _
      simp only [polar,Matrix.det_fin_three,Matrix.cons_val,Matrix.of_apply]
      linarith only [hd]
    · change (0:ℤ) < (polar c 4 4 7 v u).adjugate 2 2
      simp only [polar,Matrix.adjugate_fin_three,Matrix.cons_val,Matrix.of_apply]
      norm_num
  · refine ⟨4*u-14*v,4*v-8*u,hl,hr,he,?_⟩
    intro x y z
    change 96 * Glue.value (polar c 4 4 7 v u).adjugate x y z = _
    rw [polar_axis_completion (k := 4) (W := 4) (b := 7) (by decide) hd]
    ring

private theorem models (hres : p % 48 = 41) :
    Model p (left p) (low p) ∧ Model p (right p) (high p) := by
  unfold left right low high
  by_cases h : (p:ℤ) % 96 = 41
  · rw [if_pos h,if_pos h]
    constructor <;> apply model <;> norm_num [F] <;> omega
  · have hr : (p:ℤ) % 96 = 89 := by omega
    rw [if_neg h,if_neg h]
    constructor <;> apply model <;> norm_num [F] <;> omega

/-- No further primitive norms occur between the two first excesses.
Primitivity matters on the axis, where a multiple could otherwise appear. -/
private theorem classify (hbig : 576 < p) (hm : Model p M h)
    (hs : m ≤ high p) (ho : occurs M m) : m = 96 ∨ m = h := by
  obtain ⟨⟨x,y,z⟩,hprim,hval⟩ := ho
  obtain ⟨a,t,hl,hr,he,hf⟩ := hm.expand
  have e := hf x y z
  rw [hval] at e
  unfold high at hs
  have hp : (0:ℤ) < p := by omega
  have hproj : 6*x^2+(2*y-x)^2 < 6 := by
    by_contra! h
    linarith only [mul_le_mul_of_nonneg_left h hp.le,e,sq_nonneg (96*z+a*x+t*y),
      show 6*m ≤ (p:ℤ)+49 by omega,show 576 < (p:ℤ) by omega]
  have hx : x = 0 := by
    by_contra hx'
    have h₁ : 1 ≤ x^2 := by have := sq_pos_of_ne_zero hx'; omega
    linarith only [hproj,h₁,sq_nonneg (2*y-x)]
  subst x
  by_cases hy : y = 0
  · subst y
    have hz : z.natAbs = 1 := by simpa [sixPrimitive] using hprim
    left
    rcases (show z = 1 ∨ z = -1 by omega) with rfl|rfl <;> linarith only [e]
  right
  have hy' : y = 1 ∨ y = -1 := by
    by_contra hh
    rcases (show y ≤ -2 ∨ 2 ≤ y by omega) with h|h <;> nlinarith only [hproj,h]
  have e' : 96*m = 16*(p:ℤ)+(96*z+t*y)^2 := by
    rcases hy' with rfl|rfl <;> linarith only [e]
  have ht : (96*z+t*y)^2 ≤ 28^2 := by
    linarith only [e',show 6*m ≤ (p:ℤ)+49 by omega]
  have hz : z = 0 := by
    by_contra hz'
    have hgap : 96*z+t*y ≤ -68 ∨ 68 ≤ 96*z+t*y := by
      rcases hy' with rfl|rfl <;> simp only [mul_neg,mul_one] <;> omega
    rcases hgap with h|h <;> nlinarith only [ht,h]
  subst z
  rcases hy' with rfl|rfl <;> linarith only [e',he]

private theorem counts (hp : p.Prime) (hbig : 576 < p) (hm : Model p M h)
    (hpos : 0 < m) (hs : m ≤ high p) :
    count M m = if m = 96 ∨ m = h then 2 else 0 := by
  by_cases he : m = 96 ∨ m = h
  · rw [if_pos he]
    apply LongAxis.two_signs hp hm.adm hpos (by unfold high at hs; omega)
    obtain ⟨a,t,_,_,eh,hf⟩ := hm.expand
    rcases he with rfl|rfl
    · exact ⟨(0,0,1),by simp [sixPrimitive],by linarith only [hf 0 0 1]⟩
    · exact ⟨(0,1,0),by simp [sixPrimitive],by linarith only [hf 0 1 0,eh]⟩
  · rw [if_neg he]
    have hem : shell M m = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (fun ho => he (classify hbig hm hs ho))
    change (shell M m).ncard = 0
    rw [hem,Set.ncard_empty]

theorem counts_through (hp : p.Prime) (hbig : 576 < p) (hres : p % 48 = 41)
    (hpos : 0 < m) (hs : m ≤ high p) :
    count (left p) m = (if m = 96 ∨ m = low p then 2 else 0) ∧
    count (right p) m = (if m = 96 ∨ m = high p then 2 else 0) :=
  ⟨counts hp hbig (models hres).1 hpos hs,counts hp hbig (models hres).2 hpos hs⟩

private theorem directed (hl : 96 < h) (hu : h ≤ high p) (hk : h ≠ k)
    (hc : ∀ m : ℤ, 0 < m → m ≤ high p →
      count M m = (if m = 96 ∨ m = h then 2 else 0) ∧
      count N m = (if m = 96 ∨ m = k then 2 else 0)) :
    First M N h := by
  obtain ⟨hM,hN⟩ := hc h (by omega) hu
  rw [if_pos (Or.inr rfl)] at hM
  rw [if_neg (by omega)] at hN
  refine ⟨⟨⟨by omega,by omega⟩,?_⟩,hM,hN⟩
  rintro m ⟨hm,hex⟩
  by_contra! hlt
  obtain ⟨e₁,e₂⟩ := hc m hm (hlt.le.trans hu)
  rw [e₁,e₂] at hex
  split_ifs at hex <;> omega

theorem admissible (hres : p % 48 = 41) :
    Admissible p (left p) ∧ Admissible p (right p) :=
  ⟨(models hres).1.adm,(models hres).2.adm⟩

theorem first_excesses (hp : p.Prime) (hbig : 576 < p) (hres : p % 48 = 41) :
    First (left p) (right p) (low p) ∧ First (right p) (left p) (high p) := by
  have h₁ : 96 < low p := by unfold low; omega
  have h₂ : low p < high p := by unfold low high; omega
  exact ⟨directed h₁ h₂.le h₂.ne (fun _ => counts_through hp hbig hres),
    directed (h₁.trans h₂) le_rfl h₂.ne' (fun _ hm hs => (counts_through hp hbig hres hm hs).symm)⟩

/-- Both offsets are strictly positive. The ratio is 49 after subtracting
the common threshold p/6 from the two first positive excess norms. -/
theorem ratio (hres : p % 48 = 41) :
    6*low p-(p:ℤ) = 1 ∧ 6*high p-(p:ℤ) = 49 ∧
    6*high p-(p:ℤ) = 49*(6*low p-(p:ℤ)) := by
  unfold low high
  omega

/-- The two actual matrix types have the indicated first excesses for
infinitely many primes. -/
theorem infinitely_many :
    Set.Infinite {p : ℕ | p.Prime ∧ 576 < p ∧ p % 48 = 41 ∧
      Admissible p (left p) ∧ Admissible p (right p) ∧
      First (left p) (right p) (low p) ∧ First (right p) (left p) (high p) ∧
      6*low p-(p:ℤ) = 1 ∧ 6*high p-(p:ℤ) = 49} := by
  apply Set.infinite_iff_exists_gt.mpr
  intro n
  have hc : IsCoprime (41:ℤ) ((48:ℕ):ℤ) := ⟨-7,6,by norm_num⟩
  obtain ⟨p,hp,hprime,hr⟩ := Nat.forall_exists_prime_gt_and_zmodEq
    (max n 576) (show (48:ℕ) ≠ 0 by decide) hc
  have hres : p % 48 = 41 := by unfold Int.ModEq at hr; omega
  have hbig : 576 < p := by omega
  obtain ⟨hm,hn⟩ := admissible hres
  obtain ⟨h₁,h₅⟩ := first_excesses hprime hbig hres
  obtain ⟨hl,hh,_⟩ := ratio hres
  exact ⟨p,⟨hprime,hbig,hres,hm,hn,h₁,h₅,hl,hh⟩,by omega⟩

theorem example_617 :
    First (left 617) (right 617) 103 ∧ First (right 617) (left 617) 111 := by
  have h := first_excesses (p := 617) (by decide +kernel) (by decide) (by decide)
  rwa [show low 617 = 103 by decide,show high 617 = 111 by decide] at h

end GrossCrossings.Directional.RatioFortyNine
