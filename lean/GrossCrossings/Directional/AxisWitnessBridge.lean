import GrossCrossings.Directional.SlopeConnection
import GrossCrossings.Directional.PlaneBound

/-!
# From short representations to the alternatives along an axis

Work in centered coordinates on the left. On the right we use binary
restrictions of the quadratic form. Divisibility of the area, extension
of a saturated pair to marked bases and three-norm rigidity are kept
separate from the count comparison. The index-two case needs no assumption
that the difference norm is missing.
-/

namespace GrossCrossings.Directional

namespace WitnessBridge

abbrev Point := ℤ × ℤ × ℤ

def norm (M : Mat) (x : Point) : ℤ :=
  Glue.value M.adjugate x.1 x.2.1 x.2.2

def shell (M : Mat) (n : ℤ) : Set Point :=
  {x | sixPrimitive x ∧ norm M x = n}

def occurs (M : Mat) (n : ℤ) : Prop := (shell M n).Nonempty

/-- Signed pairing of two actual integral vectors. -/
def restriction (M : Mat) (v w : Point) (a : ℤ) : Prop :=
  ∀ i j : ℤ, norm M (i • v + j • w) =
    i^2 * norm M v + 2*i*j*a + j^2 * norm M w

structure RightForm (p : ℤ) (M : Mat) : Prop where
  nonneg : ∀ v, 0 ≤ norm M v
  definite : ∀ v, norm M v = 0 → v = 0
  area : ∀ v w, ∃ a, restriction M v w a ∧ 4*p ∣ norm M v * norm M w - a^2

variable {M N : Mat} {v w : Point} {p H d g k t l a : ℤ}

/-- The pairing in the adjugate form. -/
def pairing (M : Mat) (v w : Point) : ℤ :=
  let G := M.adjugate
  v.1 * (G 0 0*w.1 + G 0 1*w.2.1 + G 0 2*w.2.2) +
  v.2.1 * (G 1 0*w.1 + G 1 1*w.2.1 + G 1 2*w.2.2) +
  v.2.2 * (G 2 0*w.1 + G 2 1*w.2.1 + G 2 2*w.2.2)

private theorem polar_pairing (k a b c x y : ℤ) (v w : Point) :
    restriction (polar k a b c x y) v w (pairing (polar k a b c x y) v w) := by
  intro i j
  simp only [norm, Glue.value, pairing, polar, Matrix.adjugate_fin_three,
    Matrix.cons_val, Matrix.of_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

set_option maxHeartbeats 1600000 in
/-- The Gram determinant equals twice the determinant of the polar
matrix times its integral quadratic polynomial on the cross product. -/
theorem adjugate_area (k a b c x y : ℤ) (v w : Point) :
    let P := polar k a b c x y
    let r := v.2.1*w.2.2 - v.2.2*w.2.1
    let s := v.2.2*w.1 - v.1*w.2.2
    let z := v.1*w.2.1 - v.2.1*w.1
    norm P v * norm P w - pairing P v w ^ 2 =
      2*P.det * (a*r^2 + b*r*s + c*s^2 + x*r*z + y*s*z + k*z^2) := by
  simp only [norm, Glue.value, pairing, polar, Matrix.adjugate_fin_three,
    Matrix.det_fin_three, Matrix.cons_val, Matrix.of_apply]
  ring

theorem restrictions_of_admissible {P : ℕ} (h : Admissible P N) (v w : Point) :
    ∃ a, restriction N v w a ∧ 4*(P:ℤ) ∣ norm N v * norm N w - a^2 := by
  obtain ⟨hd,⟨k,a,b,c,x,y,rfl⟩,_⟩ := h
  refine ⟨_,polar_pairing k a b c x y v w,?_⟩
  have he := adjugate_area k a b c x y v w
  dsimp only at he
  rw [he,hd,show 2*(2*(P:ℤ)) = 4*(P:ℤ) by ring]
  exact dvd_mul_right _ _

/-- Integral diagonalization up to a positive scale. The map need only be
injective, which suffices for finiteness of each shell. -/
def Diagonal (M : Mat) : Prop :=
  ∃ s a b : ℤ, 0 < s ∧ 0 < a ∧ 0 < b ∧
    ∃ T : Point → Point, Function.Injective T ∧ T 0 = 0 ∧
      ∀ v, s*norm M v = a*(T v).1^2 + (T v).2.1^2 + b*(T v).2.2^2

private theorem complete (M : Mat) (F : Point → Point)
    (hi : Function.Injective F) (hz : F 0 = 0)
    (a b c d e f : ℤ) (ha : 0 < a) (hm : 0 < a*d-b^2)
    (hd : 0 < a*d*f+2*b*c*e-a*e^2-d*c^2-f*b^2)
    (hq : ∀ v, norm M v = a*(F v).1^2 + 2*b*(F v).1*(F v).2.1 +
      2*c*(F v).1*(F v).2.2 + d*(F v).2.1^2 +
      2*e*(F v).2.1*(F v).2.2 + f*(F v).2.2^2) : Diagonal M := by
  let T : Point → Point := fun v =>
    (a*(F v).1+b*(F v).2.1+c*(F v).2.2,
     (a*d-b^2)*(F v).2.1+(a*e-b*c)*(F v).2.2, (F v).2.2)
  refine ⟨_,_,_,mul_pos ha hm,hm,mul_pos ha hd,T,?_,?_,?_⟩
  · intro v w he
    simp only [T,Prod.mk.injEq] at he
    obtain ⟨hx,hy,he⟩ := he
    rw [he] at hy hx
    have he' := mul_left_cancel₀ hm.ne' (add_right_cancel hy)
    rw [he'] at hx
    exact hi (Prod.ext (mul_left_cancel₀ ha.ne' (add_right_cancel (add_right_cancel hx)))
      (Prod.ext he' he))
  · simp [T,hz]
  · intro v
    rw [hq]
    dsimp only [T]
    ring

set_option maxHeartbeats 800000 in
theorem diagonal_of_admissible {P : ℕ} (hp : 0 < P) (h : Admissible P M) :
    Diagonal M := by
  obtain ⟨hd,⟨k,a,b,c,x,y,rfl⟩,hpos⟩ := h
  let S := polar k a b c x y
  let G := S.adjugate
  have hd' : 0 < S.det := by
    change 0 < (polar k a b c x y).det
    rw [hd]
    exact mul_pos (by decide) (by exact_mod_cast hp)
  rcases hpos with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · let F : Point → Point := fun v => (v.2.2,v.2.1,v.1)
    have hinj : Function.Injective F := by
      rintro ⟨u,v,w⟩ ⟨u',v',w'⟩ he
      simp only [F,Prod.mk.injEq] at he ⊢
      exact ⟨he.2.2,he.2.1,he.1⟩
    refine complete S F hinj rfl (G 2 2) (G 2 1) (G 2 0) (G 1 1) (G 1 0) (G 0 0) h₂ ?_ ?_ ?_
    · refine lt_of_lt_of_eq (mul_pos hd' h₁) ?_
      simp only [S,G,polar,Matrix.adjugate_fin_three,Matrix.det_fin_three,
        Matrix.cons_val,Matrix.of_apply]
      ring
    · refine lt_of_lt_of_eq (sq_pos_of_pos hd') ?_
      simp only [S,G,polar,Matrix.adjugate_fin_three,Matrix.det_fin_three,
        Matrix.cons_val,Matrix.of_apply]
      ring
    · intro v
      simp only [S,G,F,norm,Glue.value,polar,Matrix.adjugate_fin_three,
        Matrix.cons_val,Matrix.of_apply]
      ring
  · refine complete S id Function.injective_id rfl (G 0 0) (G 0 1) (G 0 2)
      (G 1 1) (G 1 2) (G 2 2) h₂ ?_ ?_ ?_
    · refine lt_of_lt_of_eq (mul_pos hd' h₁) ?_
      simp only [S,G,polar,Matrix.adjugate_fin_three,Matrix.det_fin_three,
        Matrix.cons_val,Matrix.of_apply]
      ring
    · refine lt_of_lt_of_eq (sq_pos_of_pos hd') ?_
      simp only [S,G,polar,Matrix.adjugate_fin_three,Matrix.det_fin_three,
        Matrix.cons_val,Matrix.of_apply]
      ring
    · intro v
      simp only [S,G,id_eq,norm,Glue.value,polar,Matrix.adjugate_fin_three,
        Matrix.cons_val,Matrix.of_apply]
      ring

theorem right_of_admissible {P : ℕ} (hp : 0 < P) (h : Admissible P M) :
    RightForm P M := by
  obtain ⟨s,a,b,hs,ha,hb,T,hi,h₀,he⟩ := diagonal_of_admissible hp h
  refine ⟨?_,?_,restrictions_of_admissible h⟩
  · intro v
    apply nonneg_of_mul_nonneg_right _ hs
    rw [he]
    exact add_nonneg (add_nonneg (mul_nonneg ha.le (sq_nonneg _)) (sq_nonneg _))
      (mul_nonneg hb.le (sq_nonneg _))
  · intro v hv
    have e := he v
    rw [hv,mul_zero] at e
    have ha' := mul_nonneg ha.le (sq_nonneg (T v).1)
    have hb' := mul_nonneg hb.le (sq_nonneg (T v).2.2)
    have hmid := sq_nonneg (T v).2.1
    have e₁ : (T v).1^2 = 0 :=
      (mul_eq_zero.mp (by linarith only [e,ha',hb',hmid] : a*(T v).1^2 = 0)).resolve_left ha.ne'
    have e₂ : (T v).2.1^2 = 0 := by linarith only [e,ha',hb',hmid]
    have e₃ : (T v).2.2^2 = 0 :=
      (mul_eq_zero.mp (by linarith only [e,ha',hb',hmid] : b*(T v).2.2^2 = 0)).resolve_left hb.ne'
    apply hi
    rw [h₀]
    exact Prod.ext (sq_eq_zero_iff.mp e₁)
      (Prod.ext (sq_eq_zero_iff.mp e₂) (sq_eq_zero_iff.mp e₃))

theorem shell_finite {P : ℕ} (hp : 0 < P) (h : Admissible P M) (n : ℤ) :
    (shell M n).Finite := by
  obtain ⟨s,a,b,hs,ha,hb,T,hi,_,he⟩ := diagonal_of_admissible hp h
  let I : Finset ℤ := Finset.Icc (-(s*n+1)) (s*n+1)
  have bound {u : ℤ} (hu : u^2 ≤ s*n) : u ∈ I := by
    simp only [I,Finset.mem_Icc]
    constructor <;> nlinarith only [hu,sq_nonneg (u-1),sq_nonneg (u+1),sq_nonneg u]
  apply Set.Finite.of_finite_image (f := T) _ hi.injOn
  apply (I.product (I.product I)).finite_toSet.subset
  rintro _ ⟨v,⟨_,hv⟩,rfl⟩
  have e := he v
  rw [hv] at e
  have hx := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (sq_nonneg (T v).1)
  have hz := mul_le_mul_of_nonneg_right (show 1 ≤ b by omega) (sq_nonneg (T v).2.2)
  change T v ∈ I ×ˢ (I ×ˢ I)
  simp only [Finset.mem_product]
  refine ⟨bound ?_,bound ?_,bound ?_⟩ <;>
    linarith only [e,hx,hz,sq_nonneg (T v).1,sq_nonneg (T v).2.1,sq_nonneg (T v).2.2]

theorem restriction.pm (ha : restriction M v w a) :
    norm M (v+w) = norm M v + norm M w + 2*a ∧
    norm M (v-w) = norm M v + norm M w - 2*a := by
  have h₁ := ha 1 1
  have h₂ := ha 1 (-1)
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at h₁ h₂
  constructor <;> linarith only [h₁, h₂]

/-- Sign transfer, including the case where one pairing vanishes. -/
theorem short_sign (hp : Prime p) (hpos : 0 < p)
    (ha : -p < a ∧ a < p) (ht : -p < t ∧ t < p)
    (h : 4*p ∣ a^2-t^2) : a = t ∨ a = -t := by
  have h₂ : (2 : ℤ) ∣ a^2-t^2 :=
    (show (2 : ℤ) ∣ 4*p from ⟨2*p, by ring⟩).trans h
  rw [show a^2-t^2 = (a-t)*(a+t) by ring] at h₂
  have he := Int.prime_two.dvd_or_dvd h₂
  obtain ⟨A,hA⟩ : (2 : ℤ) ∣ a-t := by omega
  obtain ⟨B,hB⟩ : (2 : ℤ) ∣ a+t := by omega
  have hab : p ∣ A*B := by
    obtain ⟨j,hj⟩ := h
    have hh : (a-t)*(a+t) = (2*A)*(2*B) := by rw [hA,hB]
    exact ⟨j, by linarith only [hh,hj]⟩
  rcases hp.dvd_or_dvd hab with h' | h'
  · have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h' (by omega)
    omega
  · have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h' (by omega)
    omega

theorem RightForm.small_pair (h : RightForm p M) (ha : restriction M v w a)
    (hv : norm M v < p) (hw : norm M w < p) : -p < a ∧ a < p := by
  have h₁ := h.nonneg (v+w)
  have h₂ := h.nonneg (v-w)
  rw [ha.pm.1] at h₁
  rw [ha.pm.2] at h₂
  omega

theorem short_unique (hp : Prime p) (hpos : 0 < p) (h : RightForm p M)
    (he : norm M v = norm M w) (hs : norm M w < p) :
    v = w ∨ v = -w := by
  obtain ⟨a,ha,had⟩ := h.area v w
  have h' : 4*p ∣ a^2 - norm M w ^ 2 := by
    rw [he, ← sq] at had
    exact dvd_sub_comm.mp had
  have hlo := h.nonneg w
  have hsign := short_sign hp hpos (h.small_pair ha (he ▸ hs) hs)
    ⟨by omega,hs⟩ h'
  rcases hsign with h₁ | h₂
  · left
    apply sub_eq_zero.mp
    exact h.definite _ (by rw [ha.pm.2, he, h₁]; ring)
  · right
    apply eq_neg_of_add_eq_zero_left
    exact h.definite _ (by rw [ha.pm.1, he, h₂]; ring)

def twice (v : Point) : Prop := ∃ z : Point, v = (2:ℤ) • z

theorem prim_not_twice (hv : sixPrimitive v) : ¬ twice v := by
  rintro ⟨z,rfl⟩
  have h : ∀ j : ℤ, (2 : ℕ) ∣ ((2 : ℤ) • j).natAbs := by
    intro j
    rw [smul_eq_mul, Int.natAbs_mul]
    exact dvd_mul_right 2 _
  have hc := Nat.dvd_gcd (h z.1) (Nat.dvd_gcd (h z.2.1) (h z.2.2))
  simp only [sixPrimitive, Prod.smul_fst, Prod.smul_snd] at hv
  rw [hv] at hc
  norm_num at hc

theorem missing_of_twice (hp : Prime p) (hpos : 0 < p) (h : RightForm p M)
    (he : norm M v = d) (hs : d < p) (ht : twice v) : ¬ occurs M d := by
  rintro ⟨w,hw,hw'⟩
  apply prim_not_twice hw
  rcases short_unique hp hpos h (hw'.trans he.symm) (he ▸ hs) with h₁ | h₂
  · rwa [h₁]
  obtain ⟨z,hz⟩ := ht
  exact ⟨-z, by rw [h₂,hz,smul_neg]⟩

/-- A nontrivial divisor of the image of w modulo the line spanned by v.
For primitive v, the absence of such a divisor means the pair extends. -/
def defect (v w : Point) : Prop :=
  ∃ (m i : ℤ) (z : Point), 2 ≤ m ∧ w = i • v + m • z

/-- The index square is forced by the binary restriction; no saturation
index, or divisibility of that index, is assumed as input. -/
theorem index_square {i m : ℤ} {z : Point}
    (h : RightForm p M) (ha : restriction M v w a) (hpos : 0 < p)
    (he : norm M v * norm M w - a^2 = 4*p*k) (hw : w = i • v + m • z) :
    m^2 ∣ k := by
  obtain ⟨r,hr,hrd⟩ := h.area v z
  have h₁ := hr i m
  rw [← hw] at h₁
  have h₂ := hr (1+i) m
  rw [add_smul, one_smul, add_assoc, ← hw, ha.pm.1] at h₂
  have h₃ : a = i*norm M v + m*r := by linarith only [h₁,h₂]
  have hid : norm M v * norm M w - a^2 =
      m^2 * (norm M v * norm M z - r^2) := by
    rw [h₃,h₁]
    ring
  obtain ⟨j,hj⟩ := hrd
  rw [he,hj] at hid
  exact ⟨j,mul_left_cancel₀ (show 4*p ≠ 0 by omega)
    (by linarith only [hid] : 4*p*k = 4*p*(m^2*j))⟩

theorem small_index {m : ℤ} (hk : 0 < k) (hs : k < 6)
    (hm : 2 ≤ m) (he : m^2 ∣ k) : k = 4 ∧ m = 2 := by
  have ht := Int.le_of_dvd hk he
  have h₂ : m = 2 := by nlinarith only [ht,hs,hm]
  rw [h₂] at he
  norm_num at he
  omega

theorem twice_pm {i : ℤ} {z : Point} (hw : sixPrimitive w)
    (he : w = i • v + (2:ℤ) • z) : twice (v+w) ∧ twice (v-w) := by
  have hodd : ¬ (2:ℤ) ∣ i := by
    rintro ⟨u,rfl⟩
    apply prim_not_twice hw
    exact ⟨u • v + z, by rw [he,mul_smul,smul_add]⟩
  obtain ⟨j,hj⟩ : 2 ∣ i-1 := by omega
  have hw' : w = v + (2:ℤ) • (j • v + z) := by
    rw [he, show i = 1+2*j by omega, add_smul, one_smul, mul_smul, smul_add, add_assoc]
  refine ⟨⟨v + (j • v + z),?_⟩, ⟨-(j • v + z),?_⟩⟩
  · rw [hw', ← add_assoc, ← two_smul ℤ]
    simp only [smul_add]
  · rw [hw', sub_add_eq_sub_sub, sub_self, zero_sub, smul_neg]

open Matrix

/-- Input only when the plane extends on both sides. In extended bases
the two polar matrices display the same marked plane and remain inequivalent.
The sign of the first basis vector on the left can be changed if needed. -/
def MarkedBases (p d g a : ℤ) : Prop :=
  ∃ i j A B C x y A' B' C' x' y' : ℤ,
    (polar i A B C x y).det = 2*p ∧ (polar j A' B' C' x' y').det = 2*p ∧
    markedGram (polar i A B C x y) = (g,d,a) ∧
    markedGram (polar j A' B' C' x' y') = (g,d,a) ∧
    ¬ ∃ P : Mat, P.det = 1 ∧
      (polar j A' B' C' x' y').adjugate = Pᵀ * (polar i A B C x y).adjugate * P

theorem MarkedBases.lower (hb : MarkedBases p d g a) (hpos : 0 < p)
    (hodd : ¬ 2 ∣ p) (hk : 0 < k) (ha : d*g-a^2 = 4*p*k) : 6 ≤ k := by
  obtain ⟨i,j,A,B,C,x,y,A',B',C',x',y',hM,hN,hG,hG',hne⟩ := hb
  have he : area (polar i A B C x y) = 4*p*k := by
    simp only [markedGram,Prod.mk.injEq] at hG
    rw [area,hG.1,hG.2.1,hG.2.2,ha]
  have hint := plane_bound hpos hodd hM hN (hG.trans hG'.symm)
    (he.symm ▸ mul_pos (show 0 < 4*p by omega) hk) hne
  rw [he] at hint
  exact le_of_mul_le_mul_left (by linarith only [hint] : 4*p*6 ≤ 4*p*k)
    (show 0 < 4*p by omega)

/-- Only required on a short matched pair, and only for saturated planes. -/
def ExtensionInput (p : ℤ) (M : Mat) (d g t : ℤ) : Prop :=
  ∀ v w a, v ∈ shell M d → w ∈ shell M g → restriction M v w a →
    (a = t ∨ a = -t) → ¬ defect v w → MarkedBases p d g a

/-- Two matched short norms force either the large-index alternative, or a
specific *primitive* failure at the difference norm. -/
theorem matched (hp : Prime p) (hpos : 0 < p) (hodd : ¬ 2 ∣ p)
    (h : RightForm p M) (hb : ExtensionInput p M d g t)
    (hk : 0 < k) (ht : 0 ≤ t) (ht' : 2*t ≤ d)
    (he : d*g = 4*p*k+t^2) (hs : d+g < p)
    (hv : occurs M d) (hw : occurs M g) :
    (k = 4 ∧ ¬ occurs M (d+g-2*t)) ∨ 6 ≤ k := by
  obtain ⟨v,hv⟩ := hv
  obtain ⟨w,hw⟩ := hw
  have hd : norm M v = d := hv.2
  have hg : norm M w = g := hw.2
  have hd₀ := h.nonneg v
  have hg₀ := h.nonneg w
  obtain ⟨a,ha,had⟩ := h.area v w
  rw [hd,hg] at had
  have hass : a = t ∨ a = -t := by
    apply short_sign hp hpos (h.small_pair ha (by omega) (by omega)) (by omega)
    rw [show a^2-t^2 = 4*p*k - (d*g-a^2) by linarith only [he]]
    exact dvd_sub (dvd_mul_right _ _) had
  have he' : d*g-a^2 = 4*p*k := by
    rcases hass with e | e <;> rw [e] <;> linarith only [he]
  by_cases hh : 6 ≤ k
  · exact Or.inr hh
  have hdef : defect v w := by
    by_contra hsat
    exact hh ((hb v w a hv hw ha hass hsat).lower hpos hodd hk he')
  obtain ⟨m,i,z,hm,hz⟩ := hdef
  have hsq := index_square h ha hpos (k := k) (by rw [hd,hg,he']) hz
  obtain ⟨hk',rfl⟩ := small_index hk (by omega) hm hsq
  obtain ⟨hplus,hminus⟩ := twice_pm hw.1 hz
  refine Or.inl ⟨hk',?_⟩
  rcases hass with e | e
  · exact missing_of_twice hp hpos h (by rw [ha.pm.2,hd,hg,e]) (by omega) hminus
  · exact missing_of_twice hp hpos h (by rw [ha.pm.1,hd,hg,e]; ring) (by omega) hplus

/-- Ordinary representation suffices for the three-norm obstruction.
This is the rigidity assumption for two distinct types in the chosen basis. -/
def represents (M : Mat) (n : ℤ) : Prop := ∃ v : Point, norm M v = n

def ThreeNorms (p : ℤ) (M : Mat) (d g l : ℤ) : Prop :=
  d < p → g < p → l < p →
    represents M d → represents M g → represents M l → False

theorem occurs.ordinary (h : occurs M d) : represents M d := by
  obtain ⟨v,_,he⟩ := h
  exact ⟨v,he⟩

/-- The missing-shell alternatives do not involve the first excess.
There is no inference of a missing third norm if it lies outside the
range of three-norm rigidity. -/
theorem missing_alternatives (hp : Prime p) (hpos : 0 < p) (hodd : ¬ 2 ∣ p)
    (h : RightForm p M) (hb : ExtensionInput p M d g t)
    (hr : ThreeNorms p M d g l)
    (hd : 0 < d) (hg : d ≤ g) (hk : 0 < k) (ht : 0 ≤ t) (ht' : 2*t ≤ d)
    (he : d*g = 4*p*k+t^2) (hs : d+g < p) :
    ¬ occurs M d ∨ ¬ occurs M g ∨ (k = 4 ∧ ¬ occurs M (d+g-2*t)) ∨
      (6 ≤ k ∧ (p ≤ l ∨ ¬ occurs M l)) := by
  by_cases hv : occurs M d
  · right
    by_cases hw : occurs M g
    · right
      rcases matched hp hpos hodd h hb hk ht ht' he hs hv hw with h₁ | h₁
      · exact Or.inl h₁
      refine Or.inr ⟨h₁,?_⟩
      rcases le_or_gt p l with hl | hl
      · exact Or.inl hl
      · exact Or.inr (fun hu => hr (by omega) (by omega) hl hv.ordinary hw.ordinary hu.ordinary)
    · exact Or.inl hw
  · exact Or.inl hv

/-- The left basis is already centered and oriented so the first
pairing is nonnegative. All four candidate vectors are primitive. -/
structure BasisValues (M : Mat) (d g l t : ℤ) : Prop where
  axis : norm M (1,0,0) = d
  first : norm M (0,1,0) = g
  second : norm M (0,0,1) = l
  diff : norm M (1,-1,0) = d+g-2*t

/-- Only the one-sided comparison before H is used. We do not need
any representation agreement or multiplicity hypothesis at H. -/
def Before (M N : Mat) (H : ℤ) : Prop :=
  ∀ n : ℤ, 0 < n → n < H → count M n ≤ count N n

theorem Before.by_missing (h : Before M N H)
    (hf : ∀ n, 0 < n → (shell M n).Finite)
    (hd : 0 < d) (hv : sixPrimitive v) (he : norm M v = d)
    (hm : ¬ occurs N d) : H ≤ d := by
  by_contra! hlt
  have hc : 0 < count M d := (Set.ncard_pos (hf d hd)).mpr ⟨v,hv,he⟩
  have hc' := lt_of_lt_of_le hc (h d hd hlt)
  exact hm (Set.nonempty_of_ncard_ne_zero (s := shell N d) hc'.ne')

/-- The first two norms need not be assumed short. The bound on H makes
them short exactly in the branch where the matching argument is used. -/
theorem axisWitness_of_counts (hp : Prime p) (hpos : 0 < p) (hodd : ¬ 2 ∣ p)
    (h : RightForm p N) (hb : ExtensionInput p N d g t)
    (hr : ThreeNorms p N d g l) (hX : BasisValues M d g l t)
    (hf : ∀ n, 0 < n → (shell M n).Finite) (before : Before M N H)
    (hd : 0 < d) (hg : d ≤ g) (hl : 0 < l) (hk : 0 < k)
    (ht : 0 ≤ t) (ht' : 2*t ≤ d) (he : d*g = 4*p*k+t^2)
    (hh : 2*H ≤ p) : AxisWitness H d k g l t := by
  rcases le_or_gt H d with h₁ | h₁
  · exact Or.inl h₁
  rcases le_or_gt H g with h₂ | h₂
  · exact Or.inr (Or.inl h₂)
  rcases missing_alternatives hp hpos hodd h hb hr hd hg hk ht ht' he (by omega)
    with hmiss | hmiss | ⟨h₄,hmiss⟩ | ⟨h₆,hl'⟩
  · exact Or.inl (before.by_missing hf hd (by simp [sixPrimitive]) hX.axis hmiss)
  · exact Or.inr (Or.inl (before.by_missing hf (by omega) (by simp [sixPrimitive]) hX.first hmiss))
  · exact Or.inr (Or.inr (Or.inl
      ⟨h₄,before.by_missing hf (by omega) (by simp [sixPrimitive]) hX.diff hmiss⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨h₆,?_⟩))
    rcases hl' with hlarge | hmiss
    · omega
    · exact before.by_missing hf hl (by simp [sixPrimitive]) hX.second hmiss

/-- Both inputs here use the same admissibility and literal primitive counts
as the limit reduction. Only the marked extensions and the three-norm
rigidity test depend on how the two lattices are related. -/
theorem axisWitness_of_admissible {P : ℕ} (hp : P.Prime) (hp₂ : 2 < P)
    (hM : Admissible P M) (hN : Admissible P N)
    (hb : ExtensionInput P N d g t) (hr : ThreeNorms P N d g l)
    (hX : BasisValues M d g l t) (before : Before M N H)
    (hd : 0 < d) (hg : d ≤ g) (hk : 0 < k) (ht : 0 ≤ t) (ht' : 2*t ≤ d)
    (he : d*g = 4*(P:ℤ)*k+t^2) (hh : 2*H ≤ (P:ℤ)) : AxisWitness H d k g l t := by
  have hp' : Prime (P:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hodd : ¬ (2:ℤ) ∣ (P:ℤ) := by
    have hn := hp.eq_two_or_odd
    omega
  have hl : 0 < l := by
    have hf := right_of_admissible hp.pos hM
    have hv := hf.nonneg (0,0,1)
    rw [hX.second] at hv
    by_contra! hh'
    have hz := hf.definite (0,0,1) (hX.second.trans (by omega))
    exact (by decide : ((0,0,1) : Point) ≠ 0) hz
  exact axisWitness_of_counts hp' (by exact_mod_cast hp.pos) hodd
    (right_of_admissible hp.pos hN) hb hr hX
    (fun n _ => shell_finite hp.pos hM n) before hd hg hl hk ht ht' he hh

end WitnessBridge

end GrossCrossings.Directional
